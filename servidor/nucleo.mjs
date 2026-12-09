// Nucleo do servidor do Rune Survivors: contas, save na nuvem, correio, ranking da torre, loja (Stripe) e painel Admin.
// So usa coisas que existem tanto no Node quanto no Cloudflare (Request/Response, fetch, crypto.subtle).
// Quem roda: servidor.mjs (Node, para testar e para VPS) e worker.mjs (Cloudflare Pages + D1).
//
// criarNucleo({ db, cfg, paginas }) -> async (request, ip) => Response | null (null = nao e rota do servidor)
//   db: { get(sql, ...p), all(sql, ...p), run(sql, ...p) -> { changes, lastId }, batch([[sql, p], ...]) } (tudo async)
//   cfg: { adminSenha, stripeChave, stripeWebhook, site }   paginas: { loja, admin } (HTML)
import { inspecionar, DADOS_JOGO } from './vigia.mjs';
import LOJA_EXEMPLO from './loja-exemplo.json' with { type: 'json' };

const agora = () => Date.now();
const enc = new TextEncoder();
const hex = (buf) => [...new Uint8Array(buf)].map((b) => b.toString(16).padStart(2, '0')).join('');
const deHex = (s) => new Uint8Array((s.match(/../g) ?? []).map((h) => parseInt(h, 16)));
const aleatorio = (n) => hex(crypto.getRandomValues(new Uint8Array(n)));
function iguais(a, b) {
  if (a.length !== b.length) return false;
  let d = 0;
  for (let i = 0; i < a.length; i++) d |= a[i] ^ b[i];
  return d === 0;
}

// ---------- senhas ----------
// PBKDF2-SHA256. As voltas sao poucas porque o plano gratis do Cloudflare da 10 ms de CPU por pedido.
// shortcut: 10.000 voltas protegem bem menos que o recomendado (600.000); com o plano pago, suba ITER (os hashes antigos continuam valendo).
const ITER = 10000;
async function pbkdf2(senha, sal, iter) {
  const k = await crypto.subtle.importKey('raw', enc.encode(senha), 'PBKDF2', false, ['deriveBits']);
  return new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt: sal, iterations: iter }, k, 256));
}
async function hashSenha(s) {
  const sal = crypto.getRandomValues(new Uint8Array(16));
  return `pbkdf2$${ITER}$${hex(sal)}$${hex(await pbkdf2(s, sal, ITER))}`;
}
async function confere(s, guardado) {
  const [tipo, iter, sal, h] = String(guardado ?? '').split('$');
  if (tipo !== 'pbkdf2' || !h) return false;
  return iguais(await pbkdf2(s, deHex(sal), Number(iter)), deHex(h));
}
const respostasTexto = (r) => JSON.stringify(r.map((x) => String(x).trim().toLowerCase()));

// ---------- respostas ----------
class Erro extends Error { constructor(status, code, extra = {}) { super(code); this.status = status; this.code = code; this.extra = extra; } }
const falha = (status, code, extra) => { throw new Erro(status, code, extra); };
const json = (status, obj) => new Response(JSON.stringify(obj), { status, headers: { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' } });
const html = (texto) => new Response(texto, { headers: { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-cache', 'x-content-type-options': 'nosniff' } });
async function lerJson(req) {
  const t = await req.text();
  if (t.length > 6 * 1024 * 1024) falha(413, 'tooBig');
  if (!t) return {};
  try { const o = JSON.parse(t); return o && typeof o === 'object' ? o : {}; } catch { return falha(400, 'bad'); }
}

// ---------- regras ----------
const NOME = /^\w{3,16}$/;
const validaSenha = (s) => { if (typeof s !== 'string' || s.length < 8 || s.length > 200) falha(400, 'bad'); };
const validaRespostas = (r) => Array.isArray(r) && r.length === 5 && r.every((x) => typeof x === 'string' && x.length > 0 && x.length < 100);
const DOC_KEY = /^(characters\.v1|account\.v1|achievements\.v1|pets\.v1|cosmetics\.v1|run\.v1\.[\w-]{1,40}|stages-seen\.v1\.[\w-]{1,40})$/;
const LIMITE_SAVE = 1900 * 1024; // o D1 guarda no maximo 2 MB por linha
const docValido = (doc) => !!doc && typeof doc === 'object' && !Array.isArray(doc) && Object.entries(doc).every(([k, v]) => DOC_KEY.test(k) && typeof v === 'string');
const lerParte = (doc, k, padrao) => { try { return doc[k] ? JSON.parse(doc[k]) : padrao; } catch { return padrao; } };
const banido = (u) => u.banned_until !== null && u.banned_until !== undefined && (u.banned_until === 0 || u.banned_until > agora());

// anexos aceitos (do Admin e do catalogo da loja), so numeros inteiros positivos
function limparAnexo(a) {
  if (!a || typeof a !== 'object') return null;
  const int = (x) => Number.isInteger(x) && x > 0 && x < 1e9;
  const mapa = (m) => Object.fromEntries(Object.entries(m ?? {}).filter(([k, v]) => /^\d+$/.test(k) && int(v)));
  const r = {};
  if (int(a.kafra)) r.kafra = a.kafra;
  const cards = mapa(a.cards); if (Object.keys(cards).length) r.cards = cards;
  const ores = mapa(a.ores); if (Object.keys(ores).length) r.ores = ores;
  const cos = (a.cosmetics ?? []).filter(int); if (cos.length) r.cosmetics = [...new Set(cos)];
  const gear = (a.gear ?? []).filter((g) => g && int(g.itemId)).map((g) => ({ itemId: g.itemId, quality: Math.min(5, Math.max(0, g.quality | 0)), ...(g.refine > 0 ? { refine: Math.min(20, g.refine | 0) } : {}) }));
  if (gear.length) r.gear = gear;
  return Object.keys(r).length ? r : null;
}
// aplica um anexo do correio (presente do Admin ou compra da loja) no save
function aplicarAnexo(doc, a) {
  const conta = lerParte(doc, 'account.v1', null) ?? { inventory: [], cards: {}, kafra: 0, materials: {}, unlocks: [] };
  conta.inventory ??= []; conta.cards ??= {}; conta.materials ??= {};
  if (a.kafra) conta.kafra = (conta.kafra ?? 0) + a.kafra;
  for (const [id, n] of Object.entries(a.cards ?? {})) conta.cards[id] = (conta.cards[id] ?? 0) + n;
  for (const [id, n] of Object.entries(a.ores ?? {})) conta.materials[id] = (conta.materials[id] ?? 0) + n;
  if (a.jewels) { conta.jewels ??= {}; for (const [k, n] of Object.entries(a.jewels)) conta.jewels[k] = (conta.jewels[k] ?? 0) + n; }
  for (const g of a.gear ?? [])
    conta.inventory.push({ uid: aleatorio(5) + agora().toString(36), itemId: g.itemId, cards: [], quality: g.quality ?? 0, affixes: [], ...(g.refine ? { refine: g.refine } : {}) });
  doc['account.v1'] = JSON.stringify(conta);
  if (a.cosmetics?.length) {
    const c = lerParte(doc, 'cosmetics.v1', null) ?? { owned: [], worn: {} };
    c.owned ??= []; c.worn ??= {};
    for (const id of a.cosmetics) if (!c.owned.includes(id)) c.owned.push(id);
    doc['cosmetics.v1'] = JSON.stringify(c);
  }
}
// o que a conta pode oferecer no comercio da praca (o jogo ainda tira os equipados e os iniciais)
function tradavel(doc) {
  const c = lerParte(doc, 'account.v1', null) ?? {};
  return { uids: (c.inventory ?? []).map((i) => i.uid), cards: c.cards ?? {}, ores: c.materials ?? {}, kafra: c.kafra ?? 0 };
}
// Rune Coin: R$ 1,00 = 1.000 RC, ou seja 1 centavo = 10 RC
const RC_POR_CENTAVO = 10;
const COSMETICOS = new Set(DADOS_JOGO.cosmeticos);
const texto3 = (t) => (typeof t === 'object' && t ? { es: String(t.es ?? t.pt ?? ''), en: String(t.en ?? t.es ?? t.pt ?? ''), zh: String(t.zh ?? t.en ?? t.es ?? t.pt ?? '') } : { es: String(t ?? ''), en: String(t ?? ''), zh: String(t ?? '') });
function validaCatalogo(c) {
  if (!c || typeof c.moeda !== 'string' || !Array.isArray(c.pacotes) || !Array.isArray(c.visuais)) return 'O catálogo precisa de "moeda", "pacotes" e "visuais".';
  const ids = new Set();
  const idOk = (x) => x && typeof x.id === 'string' && /^[\w-]{1,40}$/.test(x.id) && !ids.has(x.id) && ids.add(x.id);
  for (const p of c.pacotes) {
    if (!idOk(p)) return `Pacote com id inválido ou repetido: ${p?.id}`;
    if (typeof p.nome !== 'string' || !p.nome) return `Pacote ${p.id} sem nome.`;
    if (!Number.isInteger(p.preco) || p.preco < 100) return `Pacote ${p.id}: "preco" é em centavos e precisa ser pelo menos 100 (R$ 1,00).`;
  }
  for (const v of c.visuais) {
    if (!idOk(v)) return `Visual com id inválido ou repetido: ${v?.id}`;
    if (!COSMETICOS.has(v.cosmetico)) return `Visual ${v.id}: o cosmético ${v.cosmetico} não existe no jogo.`;
    if (!Number.isInteger(v.preco) || v.preco < 1) return `Visual ${v.id}: "preco" é em Rune Coins e precisa ser pelo menos 1.`;
  }
  return null;
}
async function assinaturaStripeValida(segredo, bruto, cabecalho) {
  if (!segredo || !cabecalho) return false;
  const partes = String(cabecalho).split(',');
  const t = partes.find((p) => p.startsWith('t='))?.slice(2);
  if (!Number(t) || Math.abs(agora() / 1000 - Number(t)) > 600) return false;
  const k = await crypto.subtle.importKey('raw', enc.encode(segredo), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']);
  const esperado = enc.encode(hex(await crypto.subtle.sign('HMAC', k, enc.encode(`${t}.${bruto}`))));
  return partes.filter((p) => p.startsWith('v1=')).some((p) => iguais(enc.encode(p.slice(3)), esperado));
}

function criarNucleo({ db, cfg, paginas = {}, aoCarta = () => {} }) {
  // ---------- ajudantes de banco ----------
  async function limitar(chave, max, janelaMs) {
    const n = (await db.get('SELECT COUNT(*) n FROM tentativas WHERE chave = ? AND at > ?', chave, agora() - janelaMs)).n;
    if (n >= max) return false;
    await db.run('INSERT INTO tentativas (chave, at) VALUES (?, ?)', chave, agora());
    if (Math.random() < 0.02) await db.run('DELETE FROM tentativas WHERE at < ?', agora() - 7 * 864e5); // faxina de vez em quando
    return true;
  }
  const checaBan = (u) => { if (banido(u)) falha(403, 'banned', { until: u.banned_until || null, reason: u.ban_reason ?? '' }); };
  async function usuarioDaSessao(req, obrigatorio = true) {
    const t = req.headers.get('x-session') ?? '';
    const s = t ? await db.get('SELECT * FROM sessions WHERE token = ?', t) : null;
    if (!s) { if (obrigatorio) falha(401, 'session'); return null; }
    const u = await db.get('SELECT * FROM users WHERE id = ?', s.user_id);
    if (!u) falha(401, 'session');
    checaBan(u);
    if (agora() - s.last > 5 * 6e4)
      await db.batch([['UPDATE sessions SET last = ? WHERE token = ?', [agora(), t]], ['UPDATE users SET last_seen = ? WHERE id = ?', [agora(), u.id]]]);
    return u;
  }
  async function abrirSessao(u) {
    const t = aleatorio(32), n = agora();
    await db.batch([
      ['INSERT INTO sessions (token, user_id, created, last) VALUES (?, ?, ?, ?)', [t, u.id, n, n]],
      ['DELETE FROM sessions WHERE user_id = ? AND token NOT IN (SELECT token FROM sessions WHERE user_id = ? ORDER BY last DESC LIMIT 10)', [u.id, u.id]],
    ]);
    return { token: t, id: u.id, name: u.name, recovery: u.recovery ?? null };
  }
  async function lerSave(id) {
    const s = await db.get('SELECT rev, doc, updated FROM saves WHERE user_id = ?', id);
    return s ? { rev: s.rev, doc: JSON.parse(s.doc), updated: s.updated } : { rev: 0, doc: {}, updated: agora() };
  }
  // grava so se ninguem gravou antes (rev igual); devolve false se perdeu a corrida
  async function gravarSave(id, revAntes, doc) {
    const r = await db.run('UPDATE saves SET rev = ?, doc = ?, updated = ? WHERE user_id = ? AND rev = ?', revAntes + 1, JSON.stringify(doc), agora(), id, revAntes);
    return r.changes === 1;
  }
  async function catalogo() {
    const c = await db.get("SELECT valor FROM config WHERE chave = 'loja'");
    let v = LOJA_EXEMPLO;
    try { if (c) v = JSON.parse(c.valor); } catch {}
    return validaCatalogo(v) ? LOJA_EXEMPLO : v; // catalogo antigo ou estragado: volta ao exemplo
  }
  // contas GM (nome dourado): lista de ids guardada no config, mexida pelo painel Admin
  const gms = async () => { const c = await db.get("SELECT valor FROM config WHERE chave = 'gm'"); try { return new Set(c ? JSON.parse(c.valor) : []); } catch { return new Set(); } };
  // visuais marcados como exclusivos so ficam no save de quem comprou ou ganhou (o vigia tira de quem colocar na mao)
  const exclusivos = async () => new Set((await catalogo()).visuais.filter((v) => v.exclusivo).map((v) => v.cosmetico));
  // ---------- Rune Coin ----------
  const saldo = async (id) => (await db.get('SELECT saldo FROM carteira WHERE user_id = ?', id))?.saldo ?? 0;
  const garanteCarteira = (id) => ['INSERT INTO carteira (user_id, saldo) VALUES (?, 0) ON CONFLICT DO NOTHING', [id]];
  const mov = (id, delta, motivo, ref = null) => ['INSERT INTO extrato (user_id, delta, motivo, ref, at) VALUES (?, ?, ?, ?, ?)', [id, delta, motivo, ref, agora()]];
  // tira RC so se tiver saldo (a conta inteira acontece num comando so, sem corrida); devolve true se tirou
  async function debitar(id, quantia, motivo, ref) {
    await db.batch([garanteCarteira(id)]);
    const r = await db.run('UPDATE carteira SET saldo = saldo - ? WHERE user_id = ? AND saldo >= ?', quantia, id, quantia);
    if (r.changes !== 1) return false;
    await db.batch([mov(id, -quantia, motivo, ref)]);
    return true;
  }
  const creditar = (id, quantia, motivo, ref) => db.batch([garanteCarteira(id), ['UPDATE carteira SET saldo = saldo + ? WHERE user_id = ?', [quantia, id]], mov(id, quantia, motivo, ref)]);
  const fmtRC = (n) => n.toLocaleString('pt-BR');
  async function enviarCarta(userId, kind, title, body, attach) {
    const r = await db.run('INSERT INTO mail (user_id, kind, title, body, attach, at) VALUES (?, ?, ?, ?, ?, ?)',
      userId, kind, JSON.stringify(texto3(title)), JSON.stringify(texto3(body)), attach ? JSON.stringify(attach) : null, agora());
    if (userId) aoCarta(userId);
    return r.lastId;
  }
  async function cartasDe(u) {
    const linhas = await db.all(`SELECT m.*, s.read AS lida, s.claimed AS pega, s.deleted AS apagada FROM mail m
      LEFT JOIN mail_state s ON s.mail_id = m.id AND s.user_id = ?
      WHERE (m.user_id = ? OR (m.user_id IS NULL AND m.at >= ?)) ORDER BY m.at DESC LIMIT 100`, u.id, u.id, u.created);
    const mail = linhas.filter((m) => !m.apagada).map((m) => ({
      id: m.id, kind: m.kind, title: JSON.parse(m.title), body: JSON.parse(m.body), at: m.at, read: !!m.lida,
      ...(m.attach ? { attach: JSON.parse(m.attach), claimed: !!m.pega } : {}),
    }));
    return { mail, pending: mail.filter((m) => m.attach && !m.claimed).length };
  }
  const garanteEstado = (mailId, userId) => ['INSERT INTO mail_state (mail_id, user_id) VALUES (?, ?) ON CONFLICT DO NOTHING', [mailId, userId]];
  async function entregarCompra(stripeId) {
    const p = await db.get('SELECT * FROM purchases WHERE stripe_id = ?', stripeId);
    if (!p) return false;
    const r = await db.run("UPDATE purchases SET status = 'paga' WHERE id = ? AND status != 'paga'", p.id);
    if (r.changes !== 1) return false; // ja entregue (o Stripe repete avisos)
    const rc = p.amount * RC_POR_CENTAVO; // pelo valor pago, nao pelo catalogo de hoje
    await creditar(p.user_id, rc, 'compra', stripeId);
    await enviarCarta(p.user_id, 'notice', { es: `+${fmtRC(rc)} Rune Coins`, en: `+${fmtRC(rc)} Rune Coins`, zh: `+${fmtRC(rc)} Rune Coins` },
      { es: '¡Gracias por apoyar Rune Survivors! Tus Rune Coins ya están en tu cuenta: úsalas en la Tienda.', en: 'Thanks for supporting Rune Survivors! Your Rune Coins are in your account: spend them in the Shop.', zh: '感謝你支持 Rune Survivors！你的 Rune Coins 已經入帳，可以在商店使用。' }, null);
    return true;
  }
  async function stripe(caminho, campos) {
    const r = await fetch(`https://api.stripe.com/v1/${caminho}`, {
      method: 'POST', headers: { authorization: `Bearer ${cfg.stripeChave}`, 'content-type': 'application/x-www-form-urlencoded' }, body: new URLSearchParams(campos),
    });
    const o = await r.json().catch(() => ({}));
    if (!r.ok) { console.error('stripe:', o?.error?.message ?? r.status); falha(502, 'stripe'); }
    return o;
  }
  const tickets = new Map(); // shortcut: tickets de recuperacao em memoria; no Cloudflare podem sumir entre pedidos, a pessoa so tenta de novo

  // ---------- rotas do jogo ----------
  const rotas = {
    'POST register': async (req, b, ip) => {
      if (!(await limitar(`reg:${ip}`, 5, 864e5))) falha(429, 'regDay');
      const name = String(b.name ?? '');
      if (!NOME.test(name)) falha(400, 'bad');
      validaSenha(b.password);
      const temRespostas = validaRespostas(b.answers);
      if (await db.get('SELECT 1 FROM users WHERE name = ?', name)) falha(409, 'taken');
      const n = agora(), pass = await hashSenha(b.password), resp = temRespostas ? await hashSenha(respostasTexto(b.answers)) : null;
      let r;
      try {
        r = await db.run('INSERT INTO users (name, pass, answers, recovery, created, last_seen, banned_until) VALUES (?, ?, ?, ?, ?, ?, NULL)',
          name, pass, resp, temRespostas ? 'set' : 'declined', n, n);
      } catch { falha(409, 'taken'); }
      await db.run('INSERT INTO saves (user_id, rev, doc, updated) VALUES (?, 0, ?, ?)', r.lastId, '{}', n); // contas novas comecam do zero
      return { ...(await abrirSessao(await db.get('SELECT * FROM users WHERE id = ?', r.lastId))), rev: 0, doc: {} };
    },
    'POST login': async (req, b, ip) => {
      const u = await db.get('SELECT * FROM users WHERE name = ?', String(b.name ?? ''));
      if (!u || !(await confere(String(b.password ?? ''), u.pass))) {
        if (!(await limitar(`login:${ip}`, 10, 6e5))) falha(429, 'slow');
        falha(401, 'wrong');
      }
      checaBan(u);
      return abrirSessao(u);
    },
    'POST logout': async (req) => { const t = req.headers.get('x-session'); if (t) await db.run('DELETE FROM sessions WHERE token = ?', t); return { ok: true }; },
    'POST recover/check': async (req, b) => {
      const u = await db.get('SELECT * FROM users WHERE name = ?', String(b.name ?? ''));
      if (!u || !u.answers) falha(401, 'wrongAnswers', { left: 0 });
      const semana = 7 * 864e5, chave = `rec:${u.id}`;
      const primeira = await db.get('SELECT COUNT(*) n, MIN(at) at FROM tentativas WHERE chave = ? AND at > ?', chave, agora() - semana);
      if (primeira.n >= 3) falha(429, 'recoverLimit', { until: primeira.at + semana });
      if (!validaRespostas(b.answers) || !(await confere(respostasTexto(b.answers), u.answers))) {
        await db.run('INSERT INTO tentativas (chave, at) VALUES (?, ?)', chave, agora());
        falha(401, 'wrongAnswers', { left: 2 - primeira.n });
      }
      const t = aleatorio(32);
      tickets.set(t, { id: u.id, ate: agora() + 6e5 });
      return { ticket: t };
    },
    'POST recover': async (req, b) => {
      const t = tickets.get(String(b.ticket ?? ''));
      tickets.delete(String(b.ticket ?? ''));
      if (!t || t.ate < agora()) falha(400, 'ticket');
      validaSenha(b.password);
      await db.batch([['UPDATE users SET pass = ? WHERE id = ?', [await hashSenha(b.password), t.id]], ['DELETE FROM sessions WHERE user_id = ?', [t.id]]]);
      const u = await db.get('SELECT * FROM users WHERE id = ?', t.id);
      checaBan(u);
      return abrirSessao(u);
    },
    'POST questions': async (req, b) => {
      const u = await usuarioDaSessao(req);
      if (u.recovery === 'declined') falha(400, 'declined');
      if (!validaRespostas(b.answers)) falha(400, 'bad');
      await db.run("UPDATE users SET answers = ?, recovery = 'set' WHERE id = ?", await hashSenha(respostasTexto(b.answers)), u.id);
      return { ok: true };
    },
    'POST questions/decline': async (req) => { const u = await usuarioDaSessao(req); await db.run("UPDATE users SET recovery = 'declined' WHERE id = ? AND recovery IS NULL", u.id); return { ok: true }; },
    'GET save': async (req) => {
      const u = await usuarioDaSessao(req), s = await lerSave(u.id);
      return { rev: s.rev, doc: s.doc, name: u.name, recovery: u.recovery ?? null, pending: [], gm: (await gms()).has(u.id), trade: tradavel(s.doc) };
    },
    'PUT save': async (req, b) => {
      const u = await usuarioDaSessao(req);
      const s = await lerSave(u.id);
      if (b.rev !== s.rev) falha(409, 'conflict', { rev: s.rev, doc: s.doc });
      let doc = b.doc;
      if (b.patch && typeof b.patch === 'object') { doc = { ...s.doc }; for (const [k, v] of Object.entries(b.patch)) if (v === null) delete doc[k]; else doc[k] = v; }
      if (!docValido(doc)) falha(400, 'bad');
      if (JSON.stringify(doc).length > LIMITE_SAVE) falha(413, 'tooBig');
      const [ganhos, vig, exc] = await Promise.all([
        db.all('SELECT cosmetic FROM ganhos WHERE user_id = ?', u.id), db.get('SELECT torre FROM vigia WHERE user_id = ?', u.id), exclusivos(),
      ]);
      const torreAntes = vig ? JSON.parse(vig.torre) : {};
      const r = inspecionar(s.doc, doc, { minutos: (agora() - s.updated) / 6e4, exclusivos: exc, ganhos: new Set(ganhos.map((g) => g.cosmetic)), torre: torreAntes });
      if (!(await gravarSave(u.id, s.rev, r.doc))) { const s2 = await lerSave(u.id); falha(409, 'conflict', { rev: s2.rev, doc: s2.doc }); }
      // ranking: so os personagens cujo andar validado mudou
      const extra = [['INSERT INTO vigia (user_id, torre) VALUES (?, ?) ON CONFLICT(user_id) DO UPDATE SET torre = excluded.torre', [u.id, JSON.stringify(r.torre)]]];
      const chars = lerParte(r.doc, 'characters.v1', []);
      for (const c of Array.isArray(chars) ? chars : []) {
        const andar = Math.min(c?.endless?.best | 0, r.torre[c?.id] | 0);
        if (andar > 0 && andar !== (torreAntes[c.id] | 0) && !c.dev && typeof c.name === 'string' && extra.length < 20)
          extra.push(['INSERT INTO torre (user_id, char_id, name, job, andar) VALUES (?, ?, ?, ?, ?) ON CONFLICT(user_id, char_id) DO UPDATE SET name = excluded.name, job = excluded.job, andar = excluded.andar',
            [u.id, String(c.id), c.name.slice(0, 24), String(c.job ?? ''), andar]]);
      }
      for (const x of r.suspeitas.slice(0, 5)) extra.push(['INSERT INTO suspeitas (user_id, at, tipo, detalhe, corrigido) VALUES (?, ?, ?, ?, ?)', [u.id, agora(), x.tipo, x.detalhe.slice(0, 500), r.corrigido ? 1 : 0]]);
      await db.batch(extra);
      // o que foi corrigido volta para o jogo, que troca o save local por este e mostra o castigo
      return r.corrigido ? { rev: s.rev + 1, doc: r.doc, pego: true, trade: tradavel(r.doc) } : { rev: s.rev + 1, trade: tradavel(r.doc) };
    },
    'POST enter': async (req) => { await usuarioDaSessao(req); return { ok: true }; },
    'GET mail': async (req) => cartasDe(await usuarioDaSessao(req)),
    'POST mail/read': async (req) => {
      const u = await usuarioDaSessao(req);
      const ids = (await cartasDe(u)).mail.filter((m) => !m.read).map((m) => m.id);
      if (ids.length) {
        const lista = ids.join(','); // so numeros do proprio banco
        await db.batch([
          [`INSERT INTO mail_state (mail_id, user_id) SELECT id, ? FROM mail WHERE id IN (${lista}) ON CONFLICT DO NOTHING`, [u.id]],
          [`UPDATE mail_state SET read = 1 WHERE user_id = ? AND mail_id IN (${lista})`, [u.id]],
        ]);
      }
      return { ok: true };
    },
    'POST mail/delete': async (req, b) => {
      const u = await usuarioDaSessao(req), m = (await cartasDe(u)).mail.find((x) => x.id === b.id);
      if (!m) falha(404, 'missing');
      if (m.attach && !m.claimed) falha(400, 'bad'); // primeiro recolhe o anexo
      await db.batch([garanteEstado(m.id, u.id), ['UPDATE mail_state SET deleted = 1 WHERE mail_id = ? AND user_id = ?', [m.id, u.id]]]);
      return { ok: true };
    },
    'POST op': async (req, b) => {
      const u = await usuarioDaSessao(req);
      if (b.op !== 'mail') falha(400, 'bad'); // o resto (joias, gacha...) roda no proprio jogo
      const m = (await cartasDe(u)).mail.find((x) => x.id === b.id);
      if (!m || !m.attach || m.claimed) falha(400, 'missing');
      // marca como recolhida antes de entregar: se dois aparelhos tentarem juntos, so um passa
      await db.run(garanteEstado(m.id, u.id)[0], m.id, u.id);
      const marca = await db.run('UPDATE mail_state SET claimed = 1, read = 1 WHERE mail_id = ? AND user_id = ? AND claimed = 0', m.id, u.id);
      if (marca.changes !== 1) falha(400, 'missing');
      const s = await lerSave(u.id);
      aplicarAnexo(s.doc, m.attach);
      if (!(await gravarSave(u.id, s.rev, s.doc))) {
        await db.run('UPDATE mail_state SET claimed = 0 WHERE mail_id = ? AND user_id = ?', m.id, u.id);
        falha(409, 'conflict', { rev: (await lerSave(u.id)).rev });
      }
      if (m.attach.cosmetics?.length) await db.batch(m.attach.cosmetics.map((id) => ['INSERT INTO ganhos (user_id, cosmetic) VALUES (?, ?) ON CONFLICT DO NOTHING', [u.id, id]]));
      return { rev: s.rev + 1, doc: s.doc };
    },
    'GET ladder': async (req, b, ip, url) => {
      const u = await usuarioDaSessao(req, false), job = url.searchParams.get('job') ?? 'all';
      const filtro = job === 'all' ? '' : 'AND t.job = ?', p = job === 'all' ? [] : [job];
      const sql = `SELECT t.user_id, t.name, t.job, t.andar FROM torre t JOIN users us ON us.id = t.user_id WHERE us.banned_until IS NULL ${filtro} ORDER BY t.andar DESC, t.name`;
      const topo = await db.all(`${sql} LIMIT 100`, ...p), gm = await gms();
      const linha = (l, i) => ({ rank: i + 1, name: l.name, job: l.job, score: l.andar, wave: l.andar, mine: !!u && l.user_id === u.id, gm: gm.has(l.user_id) });
      let me = [];
      if (u) {
        const meus = await db.all(`SELECT name, job, andar FROM torre t WHERE user_id = ? ${filtro.replace('AND t.job', 'AND job')}`, u.id, ...p);
        me = await Promise.all(meus.map(async (l) => {
          const acima = (await db.get(`SELECT COUNT(*) n FROM torre t JOIN users us ON us.id = t.user_id WHERE us.banned_until IS NULL ${filtro} AND t.andar > ?`, ...p, l.andar)).n;
          return { rank: acima + 1, name: l.name, job: l.job, score: l.andar, wave: l.andar, mine: true, gm: gm.has(u.id) };
        }));
      }
      return { season: 'all', rows: topo.map(linha), me };
    },
    // o jogo chama estas, mas nesta versao nao precisam fazer nada
    'POST visit': async () => ({ ok: true }), 'POST crash': async () => ({ ok: true }), 'POST env': async () => ({ ok: true }),
    'POST name': async () => ({ ok: true }), 'POST guest-name': async () => ({ ok: true }), 'POST guest-names': async () => ({ ok: true }),
    // loja
    'GET shop': async () => {
      const c = await catalogo();
      return {
        ativa: !!cfg.stripeChave, moeda: c.moeda, rcPorReal: RC_POR_CENTAVO * 100,
        pacotes: c.pacotes.map(({ id, nome, preco }) => ({ id, nome, preco, coins: preco * RC_POR_CENTAVO })),
        visuais: c.visuais.map(({ id, cosmetico, preco, exclusivo }) => ({ id, cosmetico, preco, exclusivo: !!exclusivo })),
      };
    },
    'GET coins': async (req) => {
      const u = await usuarioDaSessao(req);
      return { saldo: await saldo(u.id), extrato: await db.all('SELECT delta, motivo, ref, at FROM extrato WHERE user_id = ? ORDER BY at DESC, id DESC LIMIT 30', u.id) };
    },
    // comprar um visual com Rune Coin: chega no Carteiro, como presente
    'POST shop/visual': async (req, b) => {
      const u = await usuarioDaSessao(req);
      const v = (await catalogo()).visuais.find((x) => x.id === b.id);
      if (!v) falha(404, 'missing');
      const cos = lerParte((await lerSave(u.id)).doc, 'cosmetics.v1', {});
      if ((cos.owned ?? []).includes(v.cosmetico)) falha(409, 'owned');
      if (!(await debitar(u.id, v.preco, 'visual', String(v.cosmetico)))) falha(402, 'saldo', { saldo: await saldo(u.id) });
      await enviarCarta(u.id, 'gift', { es: 'Tu nuevo visual', en: 'Your new look', zh: '你的新外觀' },
        { es: 'Recógelo aquí y póntelo en el personaje.', en: 'Collect it here and wear it on your character.', zh: '在這裡領取並裝備到角色上。' }, { cosmetics: [v.cosmetico] });
      return { ok: true, saldo: await saldo(u.id) };
    },
    // passar Rune Coin para outro jogador (o "trade" da moeda)
    'POST coins/send': async (req, b) => {
      const u = await usuarioDaSessao(req);
      const quantia = Number(b.quantia);
      if (!Number.isInteger(quantia) || quantia < 1 || quantia > 1e9) falha(400, 'bad');
      const alvo = await db.get('SELECT id, name, banned_until FROM users WHERE name = ?', String(b.para ?? ''));
      if (!alvo || banido(alvo)) falha(404, 'missing');
      if (alvo.id === u.id) falha(400, 'self');
      if (!(await limitar(`rcsend:${u.id}`, 20, 36e5))) falha(429, 'slow');
      if (!(await debitar(u.id, quantia, 'enviou', alvo.name))) falha(402, 'saldo', { saldo: await saldo(u.id) });
      await creditar(alvo.id, quantia, 'recebeu', u.name);
      await enviarCarta(alvo.id, 'notice', { es: `+${fmtRC(quantia)} Rune Coins de ${u.name}`, en: `+${fmtRC(quantia)} Rune Coins from ${u.name}`, zh: `來自 ${u.name} 的 +${fmtRC(quantia)} Rune Coins` },
        { es: `${u.name} te envió ${fmtRC(quantia)} Rune Coins.`, en: `${u.name} sent you ${fmtRC(quantia)} Rune Coins.`, zh: `${u.name} 送給你 ${fmtRC(quantia)} Rune Coins。` }, null);
      return { ok: true, saldo: await saldo(u.id), para: alvo.name };
    },
    'POST shop/checkout': async (req, b) => {
      const u = await usuarioDaSessao(req);
      if (!cfg.stripeChave) falha(503, 'shopOff');
      if (!(await limitar(`buy:${u.id}`, 10, 6e5))) falha(429, 'slow');
      const c = await catalogo(), it = c.pacotes.find((i) => i.id === (b.pacote ?? b.item));
      if (!it) falha(404, 'missing');
      const base = cfg.site || new URL(req.url).origin;
      const sessao = await stripe('checkout/sessions', {
        mode: 'payment',
        'line_items[0][quantity]': '1',
        'line_items[0][price_data][currency]': c.moeda,
        'line_items[0][price_data][unit_amount]': String(it.preco),
        'line_items[0][price_data][product_data][name]': it.nome,
        'line_items[0][price_data][product_data][description]': `Moeda virtual do jogo Rune Survivors (${(it.preco * RC_POR_CENTAVO).toLocaleString('pt-BR')} Rune Coins), só para visuais. Conta: ${u.name}`,
        client_reference_id: String(u.id),
        'metadata[user]': String(u.id), 'metadata[item]': it.id, 'metadata[conta]': u.name,
        success_url: `${base}/loja?ok=1`, cancel_url: `${base}/loja?cancelado=1`,
      });
      await db.run("INSERT INTO purchases (user_id, item, name, amount, currency, stripe_id, status, at) VALUES (?, ?, ?, ?, ?, ?, 'aberta', ?)",
        u.id, it.id, it.nome, it.preco, c.moeda, sessao.id, agora());
      return { url: sessao.url };
    },
    'GET shop/purchases': async (req) => {
      const u = await usuarioDaSessao(req);
      return { compras: await db.all("SELECT name, amount, currency, status, at FROM purchases WHERE user_id = ? AND status != 'aberta' ORDER BY at DESC LIMIT 50", u.id) };
    },
  };

  // ---------- painel Admin (/admin, protegido por senha) ----------
  async function adminOk(req) {
    if (!cfg.adminSenha) return false;
    const h = req.headers.get('authorization') ?? '';
    if (!h.startsWith('Basic ')) return false;
    let senha = '';
    try { senha = new TextDecoder().decode(Uint8Array.from(atob(h.slice(6)), (c) => c.charCodeAt(0))).split(/:(.*)/s)[1] ?? ''; } catch { return false; }
    const [a, b] = await Promise.all([crypto.subtle.digest('SHA-256', enc.encode(senha)), crypto.subtle.digest('SHA-256', enc.encode(cfg.adminSenha))]);
    return iguais(new Uint8Array(a), new Uint8Array(b));
  }
  const rotasAdmin = {
    'GET resumo': async () => {
      const t = agora();
      const [contas, online, hoje, novas, sus, vendas] = await Promise.all([
        db.get('SELECT COUNT(*) n FROM users'), db.get('SELECT COUNT(DISTINCT user_id) n FROM sessions WHERE last > ?', t - 5 * 6e4),
        db.get('SELECT COUNT(DISTINCT user_id) n FROM sessions WHERE last > ?', t - 864e5), db.get('SELECT COUNT(*) n FROM users WHERE created > ?', t - 864e5),
        db.get('SELECT COUNT(DISTINCT user_id) n FROM suspeitas WHERE visto = 0'),
        db.all("SELECT currency moeda, COUNT(*) n, SUM(amount) total FROM purchases WHERE status = 'paga' GROUP BY currency"),
      ]);
      const rc = (await db.get('SELECT COALESCE(SUM(saldo), 0) n FROM carteira')).n;
      return { contas: contas.n, online: online.n, hoje: hoje.n, novasHoje: novas.n, suspeitos: sus.n, vendas, runeCoins: rc, lojaAtiva: !!cfg.stripeChave, webhook: !!cfg.stripeWebhook };
    },
    'GET contas': async (req, b, url) => ({ contas: await db.all('SELECT id, name, created, last_seen, banned_until, ban_reason FROM users WHERE name LIKE ? ORDER BY last_seen DESC LIMIT 100', `%${url.searchParams.get('q') ?? ''}%`) }),
    'GET conta': async (req, b, url) => {
      const u = await db.get('SELECT id, name, created, last_seen, banned_until, ban_reason, recovery FROM users WHERE id = ?', Number(url.searchParams.get('id')));
      if (!u) falha(404, 'missing');
      const s = await lerSave(u.id);
      const chars = lerParte(s.doc, 'characters.v1', []), conta = lerParte(s.doc, 'account.v1', {});
      return {
        conta: u, rev: s.rev, gm: (await gms()).has(u.id),
        suspeitas: await db.all('SELECT at, tipo, detalhe, corrigido, visto FROM suspeitas WHERE user_id = ? ORDER BY at DESC LIMIT 100', u.id),
        personagens: Array.isArray(chars) ? chars.map((c) => ({ nome: c.name, classe: c.job, nivel: c.level ?? null, torre: c?.endless?.best ?? 0 })) : [],
        kafra: conta?.kafra ?? 0, itens: conta?.inventory?.length ?? 0, runeCoins: await saldo(u.id),
        extrato: await db.all('SELECT delta, motivo, ref, at FROM extrato WHERE user_id = ? ORDER BY at DESC, id DESC LIMIT 50', u.id),
        compras: await db.all('SELECT name, amount, currency, status, at FROM purchases WHERE user_id = ? ORDER BY at DESC', u.id),
      };
    },
    'POST banir': async (req, b) => {
      const dias = Number(b.dias);
      const ate = b.dias === null || b.dias === 0 || !Number.isFinite(dias) ? 0 : agora() + dias * 864e5;
      await db.batch([['UPDATE users SET banned_until = ?, ban_reason = ? WHERE id = ?', [ate, String(b.motivo ?? ''), Number(b.id)]], ['DELETE FROM sessions WHERE user_id = ?', [Number(b.id)]]]);
      return { ok: true };
    },
    'POST gm': async (req, b) => {
      const ids = await gms(), id = Number(b.id);
      if (!(await db.get('SELECT 1 FROM users WHERE id = ?', id))) falha(404, 'missing');
      if (b.ligar) ids.add(id); else ids.delete(id);
      await db.run("INSERT INTO config (chave, valor) VALUES ('gm', ?) ON CONFLICT(chave) DO UPDATE SET valor = excluded.valor", JSON.stringify([...ids]));
      return { ok: true };
    },
    'POST coins': async (req, b) => {
      const id = Number(b.id), delta = Number(b.delta);
      if (!Number.isInteger(delta) || delta === 0 || Math.abs(delta) > 1e9) falha(400, 'bad');
      if (!(await db.get('SELECT 1 FROM users WHERE id = ?', id))) falha(404, 'missing');
      const motivo = `admin: ${String(b.motivo ?? '').slice(0, 80)}`;
      if (delta > 0) await creditar(id, delta, motivo);
      else if (!(await debitar(id, -delta, motivo))) falha(400, 'saldo', { mensagem: 'A conta não tem esse saldo.' });
      return { ok: true, saldo: await saldo(id) };
    },
    'POST desbanir': async (req, b) => { await db.run('UPDATE users SET banned_until = NULL, ban_reason = NULL WHERE id = ?', Number(b.id)); return { ok: true }; },
    'POST senha': async (req, b) => {
      validaSenha(b.senha);
      await db.batch([['UPDATE users SET pass = ? WHERE id = ?', [await hashSenha(b.senha), Number(b.id)]], ['DELETE FROM sessions WHERE user_id = ?', [Number(b.id)]]]);
      return { ok: true };
    },
    'POST carta': async (req, b) => {
      const para = b.para === null || b.para === 'todos' ? null : Number(b.para);
      if (para !== null && !(await db.get('SELECT 1 FROM users WHERE id = ?', para))) falha(404, 'missing');
      if (!String(b.titulo ?? '').trim()) falha(400, 'bad');
      const anexo = b.anexo ? limparAnexo(b.anexo) : null;
      if (b.anexo && !anexo) falha(400, 'bad');
      return { id: await enviarCarta(para, anexo ? 'gift' : 'notice', b.titulo, b.texto ?? '', anexo) };
    },
    'GET cartas': async () => ({ cartas: await db.all('SELECT m.id, m.user_id, u.name, m.kind, m.title, m.attach, m.at FROM mail m LEFT JOIN users u ON u.id = m.user_id ORDER BY m.at DESC LIMIT 50') }),
    // para o gerador de itens do painel: o que cada id e (nomes e icones vem do assets/manifest.json do jogo)
    'GET itens': async () => ({
      equip: Object.fromEntries(DADOS_JOGO.itens.map((id) => [id, DADOS_JOGO.venda?.[id]?.[1] ?? 'equip'])),
      cartas: DADOS_JOGO.cartas, cosmeticos: DADOS_JOGO.cosmeticos, materiais: [984, 985, 1010, 1011, 6481, 11723, 22682],
      qualidadeMax: DADOS_JOGO.qualidadeMax, refinoMax: DADOS_JOGO.refinoMax,
    }),
    'GET suspeitos': async () => ({
      contas: await db.all(`SELECT u.id, u.name, u.banned_until, COUNT(*) n, MAX(s.at) ultima, GROUP_CONCAT(DISTINCT s.tipo) tipos
        FROM suspeitas s JOIN users u ON u.id = s.user_id WHERE s.visto = 0 GROUP BY u.id ORDER BY n DESC, ultima DESC LIMIT 200`),
    }),
    'POST suspeitos/visto': async (req, b) => { await db.run('UPDATE suspeitas SET visto = 1 WHERE user_id = ?', Number(b.id)); return { ok: true }; },
    'GET loja': async () => ({ catalogo: await catalogo() }),
    'PUT loja': async (req, b) => {
      const erro = validaCatalogo(b);
      if (erro) falha(400, 'bad', { mensagem: erro });
      await db.run("INSERT INTO config (chave, valor) VALUES ('loja', ?) ON CONFLICT(chave) DO UPDATE SET valor = excluded.valor", JSON.stringify(b));
      return { ok: true };
    },
    'GET compras': async () => ({ compras: await db.all("SELECT p.*, u.name conta FROM purchases p LEFT JOIN users u ON u.id = p.user_id WHERE p.status != 'aberta' ORDER BY p.at DESC LIMIT 200") }),
  };

  // ---------- entrada ----------
  return async function atender(req, ip = '') {
    const url = new URL(req.url);
    const p = url.pathname;
    try {
      if (p.startsWith('/api/')) {
        const f = rotas[`${req.method} ${p.slice(5)}`];
        if (!f) falha(404, 'missing');
        return json(200, await f(req, req.method === 'GET' ? {} : await lerJson(req), ip, url));
      }
      if (p === '/stripe/webhook' && req.method === 'POST') {
        const bruto = await req.text();
        if (!(await assinaturaStripeValida(cfg.stripeWebhook, bruto, req.headers.get('stripe-signature')))) return json(400, { error: 'assinatura' });
        const ev = JSON.parse(bruto), obj = ev.data?.object ?? {};
        if ((ev.type === 'checkout.session.completed' || ev.type === 'checkout.session.async_payment_succeeded') && obj.payment_status === 'paid') await entregarCompra(obj.id);
        if (ev.type === 'checkout.session.expired') await db.run("UPDATE purchases SET status = 'expirada' WHERE stripe_id = ? AND status = 'aberta'", obj.id ?? '');
        return json(200, { ok: true });
      }
      // as paginas usam caminhos relativos (api/..., admin/api/...): sem barra no fim
      if (p === '/loja/' || p === '/admin/') return new Response(null, { status: 301, headers: { location: p.slice(0, -1) + url.search } });
      if (p === '/loja') return html(paginas.loja ?? '');
      if (p === '/admin' || p.startsWith('/admin/api/')) {
        if (!(await adminOk(req)))
          return cfg.adminSenha
            ? new Response('Senha do Admin', { status: 401, headers: { 'www-authenticate': 'Basic realm="Rune Survivors Admin", charset="UTF-8"' } })
            : new Response('404', { status: 404 });
        if (p === '/admin') return html(paginas.admin ?? '');
        const f = rotasAdmin[`${req.method} ${p.slice(11)}`];
        if (!f) falha(404, 'missing');
        return json(200, await f(req, req.method === 'GET' ? {} : await lerJson(req), url));
      }
      return null;
    } catch (e) {
      if (e instanceof Erro) return json(e.status, { error: e.code, ...e.extra });
      console.error(new Date().toISOString(), req.method, p, e);
      return json(500, { error: 'server' });
    }
  };
}

export { criarNucleo, aplicarAnexo, limparAnexo, hashSenha, confere };
