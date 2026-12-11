// Push Fight — servidor multiplayer (Node.js puro, sem dependências)
// Uso: node server.js   (porta = variável PORT ou 8080)
// Serve também o jogo: coloque o index.html (o jogo) na mesma pasta.
"use strict";
const http = require("http"), crypto = require("crypto"), fs = require("fs"), path = require("path");

const PORT = +process.env.PORT || 8080;
const MAX = 8;            // vagas por partida (humanos + bots)
const SEARCH_MS = 10000;  // tempo de busca por jogadores reais
const GRACE_MS = 20000;   // tempo para reconectar
const NMAPS = +process.env.NMAPS || 0; // 0 = cliente escolhe pelo índice enviado (0..n-1)

/* ---------------- WebSocket mínimo (RFC 6455) ---------------- */
function wsAccept(req, sock, onConn) {
  const key = req.headers["sec-websocket-key"];
  if (!key) return sock.destroy();
  const acc = crypto.createHash("sha1").update(key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").digest("base64");
  sock.write("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " + acc + "\r\n\r\n");
  sock.setNoDelay(true);
  const ws = { sock, open: true, onmsg: null, onclose: null, buf: Buffer.alloc(0), frag: [] };
  ws.send = (obj) => {
    if (!ws.open) return;
    const data = Buffer.from(typeof obj === "string" ? obj : JSON.stringify(obj));
    const n = data.length;
    let head;
    if (n < 126) head = Buffer.from([0x81, n]);
    else if (n < 65536) { head = Buffer.alloc(4); head[0] = 0x81; head[1] = 126; head.writeUInt16BE(n, 2); }
    else { head = Buffer.alloc(10); head[0] = 0x81; head[1] = 127; head.writeBigUInt64BE(BigInt(n), 2); }
    try { sock.write(Buffer.concat([head, data])); } catch { }
  };
  ws.close = () => {
    if (!ws.open) return; ws.open = false;
    try { sock.write(Buffer.from([0x88, 0])); sock.end(); } catch { }
    ws.onclose && ws.onclose();
  };
  sock.on("data", (chunk) => {
    ws.buf = Buffer.concat([ws.buf, chunk]);
    while (ws.buf.length >= 2) {
      const b0 = ws.buf[0], b1 = ws.buf[1], op = b0 & 15, fin = b0 & 128, masked = b1 & 128;
      let len = b1 & 127, off = 2;
      if (len === 126) { if (ws.buf.length < 4) return; len = ws.buf.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (ws.buf.length < 10) return; len = Number(ws.buf.readBigUInt64BE(2)); off = 10; }
      if (len > 1 << 20) return ws.close();
      const need = off + (masked ? 4 : 0) + len;
      if (ws.buf.length < need) return;
      let payload = ws.buf.subarray(off + (masked ? 4 : 0), need);
      if (masked) { const m = ws.buf.subarray(off, off + 4); payload = Buffer.from(payload); for (let i = 0; i < payload.length; i++) payload[i] ^= m[i & 3]; }
      ws.buf = ws.buf.subarray(need);
      if (op === 8) return ws.close();
      if (op === 9) { try { sock.write(Buffer.concat([Buffer.from([0x8a, payload.length]), payload])); } catch { } continue; }
      if (op === 10) continue;
      if (op === 1 || op === 0) {
        ws.frag.push(payload);
        if (fin) { const txt = Buffer.concat(ws.frag).toString(); ws.frag = []; let m; try { m = JSON.parse(txt); } catch { continue; } ws.onmsg && ws.onmsg(m); }
      }
    }
  });
  sock.on("close", () => { if (ws.open) { ws.open = false; ws.onclose && ws.onclose(); } });
  sock.on("error", () => { });
  onConn(ws);
}

/* ---------------- Estado ---------------- */
const players = new Map();  // token -> player
const parties = new Map();  // code -> party
let queueRooms = [];        // salas em busca
const matches = new Map();  // id -> match
let nextId = 1;
const CODE_CH = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
const mkCode = () => { let c; do { c = Array.from({ length: 5 }, () => CODE_CH[Math.random() * CODE_CH.length | 0]).join(""); } while (parties.has(c)); return c; };

const CAPS = [8, 2, 4];
const RANK_FILE = path.join(__dirname, "rank.json");
let RANK = {};
try { RANK = JSON.parse(fs.readFileSync(RANK_FILE, "utf8")) || {}; } catch {}
let rankT = null;
function rankSave() { if (rankT) return; rankT = setTimeout(() => { rankT = null; fs.writeFile(RANK_FILE, JSON.stringify(RANK), () => {}); }, 5000); }
function award(p, d) {
  if (!p || !d) return;
  const old = p.pts | 0; p.pts = Math.max(0, old + d);
  send(p, { t: "pts", d: p.pts - old, v: p.pts });
  RANK[p.tok] = { n: p.pf.n, pts: p.pts, pf: p.pf }; rankSave();
}
function rankMsg(p) {
  const all = Object.entries(RANK).filter(([, v]) => v.pts > 0).sort((a, b) => b[1].pts - a[1].pts);
  const pos = all.findIndex(([k]) => k === p.tok) + 1;
  return { t: "rank", top: all.slice(0, 20).map(([k, v]) => ({ n: v.n, pts: v.pts, pf: v.pf, me: k === p.tok })), me: { pos, pts: p.pts | 0 } };
}
const teamOf = (m, s) => (m.mode === 2 ? s >> 1 : s);
const humanAt = (m, s) => m.players.find(p => p.slot === s && p.match === m);
function scoreKill(m, slot, by) {
  if (!m.ranked) return;
  const vs = m.slots[slot];
  const killer = Number.isInteger(by) && by >= 0 && by !== slot && m.slots[by] && teamOf(m, by) !== teamOf(m, slot) ? by : -1;
  if (vs && vs.kind === "h") award(humanAt(m, slot), killer >= 0 ? -17 : -7);
  if (killer >= 0) { const ks = m.slots[killer]; if (ks.kind === "h") award(humanAt(m, killer), 15); }
  else m.alive.forEach(sl => { const x = m.slots[sl]; if (x.kind === "h" && teamOf(m, sl) !== teamOf(m, slot)) award(humanAt(m, sl), 7); });
}
function cleanPf(p) {
  p = p && typeof p === "object" ? p : {};
  return { n: String(p.n || "Jogador").replace(/[<>&"'`\\]/g, "").slice(0, 12) || "Jogador", i: p.i | 0, b: p.b | 0, v: p.v ? 1 : 0 };
}
const send = (pl, m) => pl && pl.ws && pl.ws.open && pl.ws.send(m);

/* ---------------- Grupos ---------------- */
function partyState(pa) {
  return { t: "party", code: pa.code, leader: pa.leader, ms: pa.members.map(p => ({ id: p.id, sk: p.sk, hat: p.hat, pf: p.pf, on: !!(p.ws && p.ws.open) })) };
}
function partyBc(pa) { const m = partyState(pa); pa.members.forEach(p => send(p, m)); }
function partyLeave(pl) {
  const pa = pl.party; if (!pa) return;
  pl.party = null;
  pa.members = pa.members.filter(p => p !== pl);
  send(pl, { t: "party", code: null });
  if (!pa.members.length) { parties.delete(pa.code); return; }
  if (pa.leader === pl.id) pa.leader = pa.members[0].id;
  if (pa.queue) unqueueParty(pa);
  partyBc(pa);
}

/* ---------------- Matchmaking ---------------- */
function groupOf(pl) { return pl.party ? pl.party.members.filter(p => p.ws && p.ws.open && !p.match) : [pl]; }
function enqueue(pl, mode) {
  mode = mode === 1 || mode === 2 ? mode : 0; const cap = CAPS[mode];
  if (pl.party && pl.party.leader !== pl.id) return send(pl, { t: "err", m: "Somente o líder pode iniciar a partida." });
  const grp = groupOf(pl);
  if (grp.some(p => p.qroom || p.match)) return;
  if (grp.length > cap) return send(pl, { t: "err", m: "Este modo aceita grupos de até " + cap + " jogadores." });
  let room = queueRooms.find(r => r.mode === mode && r.members.length + grp.length <= cap);
  if (!room) {
    room = { id: nextId++, members: [], t0: Date.now(), mode, cap };
    room.timer = setTimeout(() => launch(room), SEARCH_MS);
    room.tick = setInterval(() => roomBc(room), 1000);
    queueRooms.push(room);
  }
  grp.forEach(p => { p.qroom = room; room.members.push(p); });
  if (pl.party) pl.party.queue = room;
  roomBc(room);
  if (room.members.length >= room.cap && !room.full) { room.full = true; clearTimeout(room.timer); room.timer = setTimeout(() => launch(room), 1500); }
}
function roomBc(room) {
  const left = Math.max(0, SEARCH_MS - (Date.now() - room.t0));
  room.members.forEach(p => send(p, { t: "mm", n: room.members.length, left, max: room.cap }));
}
function unqueue(pl) {
  const room = pl.qroom; if (!room) return;
  const grp = pl.party && pl.party.queue === room ? room.members.filter(p => p.party === pl.party) : [pl];
  grp.forEach(p => { p.qroom = null; send(p, { t: "mmcancel" }); });
  if (pl.party) pl.party.queue = null;
  room.members = room.members.filter(p => !grp.includes(p));
  if (!room.members.length) { clearTimeout(room.timer); clearInterval(room.tick); queueRooms = queueRooms.filter(r => r !== room); }
  else roomBc(room);
}
function unqueueParty(pa) { const any = pa.members.find(p => p.qroom); any && unqueue(any); }

function launch(room) {
  clearInterval(room.tick);
  queueRooms = queueRooms.filter(r => r !== room);
  const hum = room.members.filter(p => p.ws && p.ws.open);
  room.members.forEach(p => p.qroom = null);
  if (!hum.length) return;
  const mode = room.mode | 0, cap = CAPS[mode];
  const m = { mode, id: nextId++, slots: [], seed: Math.random() * 2 ** 31 | 0, map: Math.random() * 1000 | 0, alive: new Set(), places: {}, pos: {}, lastHit: {}, host: null, over: false, t0: Date.now() };
  hum.forEach((p, i) => { m.slots.push({ slot: i, kind: "h", pid: p.id, sk: p.sk, hat: p.hat, gl: p.gl | 0, tr: p.tr | 0, pf: p.pf }); p.match = m; p.slot = i; });
  for (let i = hum.length; i < cap; i++) m.slots.push({ slot: i, kind: "b" });
  m.slots.forEach(s => m.alive.add(s.slot));
  m.players = hum;
  m.ranked = (mode === 1 || mode === 2) && new Set(hum.map(p => teamOf(m, p.slot))).size >= 2;
  m.host = hum[0];
  matches.set(m.id, m);
  hum.forEach(p => { if (p.party) p.party.queue = null; send(p, startMsg(m, p)); });
}
function startMsg(m, p, resume) {
  return { t: "start", mode: m.mode, ranked: !!m.ranked, id: m.id, you: p.slot, host: m.host ? m.host.slot : -1, seed: m.seed, map: m.map, slots: m.slots, resume: !!resume, dead: Object.entries(m.places).map(([s, pl]) => [+s, pl]), el: Date.now() - m.t0 };
}
const mbc = (m, msg, except) => m.players.forEach(p => p !== except && p.match === m && send(p, msg));
const ownerOf = (m, slot) => { const s = m.slots[slot]; if (!s) return null; return s.kind === "h" ? m.players.find(p => p.slot === slot && p.match === m) : m.host; };
const owns = (m, p, slot) => { const s = m.slots[slot]; return !!s && (s.kind === "h" ? s.pid === p.id : m.host === p); };

function kill(m, slot, by) {
  if (!m.alive.has(slot) || m.over) return;
  m.alive.delete(slot);
  scoreKill(m, slot, by);
  const place = m.alive.size + 1;
  m.places[slot] = place;
  mbc(m, { t: "dead", slot, place, by: Number.isInteger(by) ? by : -1 });
  if (new Set([...m.alive].map(x => teamOf(m, x))).size <= 1) {
    m.over = true;
    const w = [...m.alive][0];
    m.alive.forEach(x => { m.places[x] = 1; });
    mbc(m, { t: "end", winner: w == null ? -1 : w });
    setTimeout(() => endMatch(m), 30000);
  }
}
function endMatch(m) {
  matches.delete(m.id);
  m.players.forEach(p => { if (p.match === m) { p.match = null; p.slot = -1; } });
}
function leaveMatch(p) {
  const m = p.match; if (!m) return;
  p.match = null;
  if (!m.over && m.alive.has(p.slot)) kill(m, p.slot, -1);
  const slot = p.slot; p.slot = -1;
  if (m.host === p) pickHost(m);
  mbc(m, { t: "left", slot });
  if (!m.players.some(q => q.match === m)) endMatch(m);
}
function pickHost(m) {
  m.host = m.players.find(q => q.match === m && q.ws && q.ws.open) || null;
  if (m.host) mbc(m, { t: "host", slot: m.host.slot });
}

/* ---------------- Mensagens ---------------- */
function onMsg(p, msg) {
  const m = p.match;
  switch (msg.t) {
    case "rank": send(p, rankMsg(p)); break;
    case "pf": p.pf = cleanPf(msg.pf); if (RANK[p.tok]) { RANK[p.tok].n = p.pf.n; RANK[p.tok].pf = p.pf; } p.gl = msg.gl | 0; p.tr = msg.tr | 0; if (Number.isInteger(msg.sk)) p.sk = msg.sk; if (Number.isInteger(msg.hat)) p.hat = msg.hat; p.party && partyBc(p.party); break;
    case "pcreate": if (p.match) break; partyLeave(p); { const pa = { code: mkCode(), leader: p.id, members: [p], queue: null }; parties.set(pa.code, pa); p.party = pa; partyBc(pa); } break;
    case "pjoin": {
      const pa = parties.get(String(msg.code || "").toUpperCase());
      if (!pa) return send(p, { t: "err", m: "Sala não encontrada." });
      if (pa === p.party) return partyBc(pa);
      if (pa.members.length >= MAX) return send(p, { t: "err", m: "A sala está cheia." });
      if (pa.queue) return send(p, { t: "err", m: "O grupo já está procurando partida." });
      unqueue(p); partyLeave(p); pa.members.push(p); p.party = pa; partyBc(pa); break;
    }
    case "pleave": unqueue(p); partyLeave(p); break;
    case "queue": if (!p.match) enqueue(p, msg.mode | 0); break;
    case "unqueue": unqueue(p); break;
    case "st": // estado das entidades que o cliente controla
      if (!m || !Array.isArray(msg.e)) break;
      for (const s of msg.e) {
        if (!s || !owns(m, p, s.s)) continue;
        if (typeof s.x === "number") m.pos[s.s] = { x: s.x, y: s.y, z: s.z, t: Date.now() };
      }
      mbc(m, { t: "st", e: msg.e.filter(s => s && owns(m, p, s.s)) }, p);
      break;
    case "hit": { // validação de golpe
      if (!m || m.over) break;
      const a = msg.a | 0, v = msg.v | 0;
      if (!owns(m, p, a) || !m.alive.has(a) || !m.alive.has(v) || a === v) break;
      const pa = m.pos[a], pv = m.pos[v], now = Date.now();
      if (pa && pv && Math.hypot(pa.x - pv.x, pa.z - pv.z) > 5) break;           // longe demais
      if (now - (m.lastHit[a] || 0) < 900) break;                                // cadência (soco tem 3s de recarga)
      m.lastHit[a] = now;
      const o = ownerOf(m, v); if (!o) break;
      const out = { t: "hit", a, v, kx: +msg.kx || 0, kz: +msg.kz || 0, vy: +msg.vy || 0, dp: Math.min(20, Math.max(0, +msg.dp || 0)), doom: msg.doom ? 1 : 0, hit: Math.min(2, +msg.hit || 0), hdx: +msg.hdx || 0, hdz: +msg.hdz || 0, hpw: +msg.hpw || 0 };
      if (Math.hypot(out.kx, out.kz) > 90) break;
      if (o === p) break; // dono local já aplicou
      send(o, out);
      mbc(m, { t: "fxhit", a, v }, o === p ? null : p);
      break;
    }
    case "dead": if (m && owns(m, p, msg.s | 0)) kill(m, msg.s | 0, msg.by); break;
    case "lz": if (m && m.host === p) mbc(m, { t: "lz", k: msg.k | 0, o: +msg.o || 0, sd: msg.sd | 0, tg: msg.tg | 0 }, p); break;
    case "leave": leaveMatch(p); break;
    case "ping": send(p, { t: "pong", c: msg.c }); break;
  }
}

/* ---------------- HTTP + upgrade ---------------- */
// versão do jogo = hash do index.html + server.js (muda a cada atualização e dispara a tela de atualizar)
const APP_VER = (() => { try { const h = crypto.createHash("md5"); h.update(fs.readFileSync(path.join(__dirname, "index.html"))); h.update(fs.readFileSync(__filename)); return h.digest("hex").slice(0, 10); } catch { return "0"; } })();
const server = http.createServer((req, res) => {
  let f = decodeURIComponent((req.url || "/").split("?")[0]);
  if (f === "/health") { res.writeHead(200, { "content-type": "text/plain" }); return res.end("ok " + players.size); }
  if (f === "/" || f === "") f = "/index.html";
  const fp = path.join(__dirname, path.normalize(f).replace(/^(\.\.[\/\\])+/, ""));
  if (!fp.startsWith(__dirname) || fp.endsWith(".js") && path.basename(fp) === "server.js") { res.writeHead(404); return res.end(); }
  if (f === "/version.json") { res.writeHead(200, { "content-type": "application/json", "cache-control": "no-store" }); return res.end(JSON.stringify({ v: APP_VER })); }
  fs.readFile(fp, (err, data) => {
    if (err) { res.writeHead(404); return res.end("not found"); }
    const ext = path.extname(fp).toLowerCase();
    if (path.basename(fp) === "index.html") data = Buffer.from(data.toString("utf8").replace("</head>", '<meta name="pb-version" content="' + APP_VER + '">\n</head>'));
    res.writeHead(200, { "content-type": { ".html": "text/html; charset=utf-8", ".json": "application/json", ".png": "image/png", ".js": "text/javascript" }[ext] || "application/octet-stream", "cache-control": "no-cache" });
    res.end(data);
  });
});
server.on("upgrade", (req, sock) => {
  if ((req.headers.upgrade || "").toLowerCase() !== "websocket") return sock.destroy();
  wsAccept(req, sock, (ws) => {
    let p = null;
    ws.onmsg = (msg) => {
      if (!p) {
        if (msg.t !== "hello") return;
        const old = msg.tok && players.get(msg.tok);
        if (old) { // reconexão
          p = old; clearTimeout(p.gone);
          if (p.ws && p.ws !== ws && p.ws.open) { p.ws.onclose = null; p.ws.close(); }
          p.ws = ws;
        } else {
          const tok = /^[a-f0-9]{24}$/.test(msg.tok || "") ? msg.tok : crypto.randomBytes(12).toString("hex");
          p = { id: nextId++, tok, ws, pf: cleanPf(msg.pf), sk: msg.sk | 0, hat: msg.hat | 0, gl: msg.gl | 0, tr: msg.tr | 0, pts: (RANK[tok] && RANK[tok].pts) | 0, party: null, qroom: null, match: null, slot: -1 };
          players.set(tok, p);
        }
        if (msg.pf) p.pf = cleanPf(msg.pf);
        if (Number.isInteger(msg.sk)) p.sk = msg.sk;
        if (Number.isInteger(msg.hat)) p.hat = msg.hat;
        p.gl = msg.gl | 0; p.tr = msg.tr | 0;
        send(p, { t: "welcome", id: p.id, tok: p.tok, pts: p.pts | 0 });
        if (p.party) partyBc(p.party);
        if (p.match && !p.match.over) { send(p, startMsg(p.match, p, true)); if (!p.match.host) pickHost(p.match); }
        return;
      }
      try { onMsg(p, msg); } catch (e) { console.error(e); }
    };
    ws.onclose = () => {
      if (!p || p.ws !== ws) return;
      unqueue(p);
      if (p.party) partyBc(p.party);
      const m = p.match;
      if (m && m.host === p) { // migra o host para outro jogador já
        const nh = m.players.find(q => q !== p && q.match === m && q.ws && q.ws.open);
        if (nh) { m.host = nh; mbc(m, { t: "host", slot: nh.slot }); }
      }
      p.gone = setTimeout(() => { // não voltou a tempo
        leaveMatch(p); partyLeave(p); players.delete(p.tok);
      }, GRACE_MS);
    };
  });
});
server.listen(PORT, () => console.log("Push Fight servidor na porta " + PORT));
module.exports = { server };
