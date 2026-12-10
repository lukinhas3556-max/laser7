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
function enqueue(pl) {
  if (pl.party && pl.party.leader !== pl.id) return send(pl, { t: "err", m: "Somente o líder pode iniciar a partida." });
  const grp = groupOf(pl);
  if (grp.some(p => p.qroom || p.match)) return;
  let room = queueRooms.find(r => r.members.length + grp.length <= MAX);
  if (!room) {
    room = { id: nextId++, members: [], t0: Date.now() };
    room.timer = setTimeout(() => launch(room), SEARCH_MS);
    room.tick = setInterval(() => roomBc(room), 1000);
    queueRooms.push(room);
  }
  grp.forEach(p => { p.qroom = room; room.members.push(p); });
  if (pl.party) pl.party.queue = room;
  roomBc(room);
}
function roomBc(room) {
  const left = Math.max(0, SEARCH_MS - (Date.now() - room.t0));
  room.members.forEach(p => send(p, { t: "mm", n: room.members.length, left, max: MAX }));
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
  const m = { id: nextId++, slots: [], seed: Math.random() * 2 ** 31 | 0, map: Math.random() * 1000 | 0, alive: new Set(), places: {}, pos: {}, lastHit: {}, host: null, over: false, t0: Date.now() };
  hum.forEach((p, i) => { m.slots.push({ slot: i, kind: "h", pid: p.id, sk: p.sk, hat: p.hat, pf: p.pf }); p.match = m; p.slot = i; });
  for (let i = hum.length; i < MAX; i++) m.slots.push({ slot: i, kind: "b" });
  m.slots.forEach(s => m.alive.add(s.slot));
  m.players = hum;
  m.host = hum[0];
  matches.set(m.id, m);
  hum.forEach(p => { if (p.party) p.party.queue = null; send(p, startMsg(m, p)); });
}
function startMsg(m, p, resume) {
  return { t: "start", id: m.id, you: p.slot, host: m.host ? m.host.slot : -1, seed: m.seed, map: m.map, slots: m.slots, resume: !!resume, dead: Object.entries(m.places).map(([s, pl]) => [+s, pl]), el: Date.now() - m.t0 };
}
const mbc = (m, msg, except) => m.players.forEach(p => p !== except && p.match === m && send(p, msg));
const ownerOf = (m, slot) => { const s = m.slots[slot]; if (!s) return null; return s.kind === "h" ? m.players.find(p => p.slot === slot && p.match === m) : m.host; };
const owns = (m, p, slot) => { const s = m.slots[slot]; return !!s && (s.kind === "h" ? s.pid === p.id : m.host === p); };

function kill(m, slot, by) {
  if (!m.alive.has(slot) || m.over) return;
  m.alive.delete(slot);
  const place = m.alive.size + 1;
  m.places[slot] = place;
  mbc(m, { t: "dead", slot, place, by: Number.isInteger(by) ? by : -1 });
  if (m.alive.size <= 1) {
    m.over = true;
    const w = [...m.alive][0];
    if (w != null) m.places[w] = 1;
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
    case "pf": p.pf = cleanPf(msg.pf); if (Number.isInteger(msg.sk)) p.sk = msg.sk; if (Number.isInteger(msg.hat)) p.hat = msg.hat; p.party && partyBc(p.party); break;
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
    case "queue": if (!p.match) enqueue(p); break;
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
  if (f === "/.well-known/assetlinks.json") { // verificação do APK (TWA) — remove a barra de endereço
    const pkg = process.env.APP_PACKAGE || "com.onrender.laser7.twa", sha = process.env.APP_SHA256 || "B6:3D:80:FE:0F:D2:28:1B:CE:BF:95:95:58:6D:A7:B4:F5:9A:EB:DC:71:1D:4C:32:21:30:18:35:05:A3:C1:16";
    let body = null;
    if (pkg && sha) body = JSON.stringify([{ relation: ["delegate_permission/common.handle_all_urls"], target: { namespace: "android_app", package_name: pkg, sha256_cert_fingerprints: sha.split(",").map(x => x.trim()).filter(Boolean) } }]);
    else { try { body = fs.readFileSync(path.join(__dirname, ".well-known", "assetlinks.json")); } catch { } }
    if (!body) { res.writeHead(404); return res.end("not found"); }
    res.writeHead(200, { "content-type": "application/json", "access-control-allow-origin": "*" });
    return res.end(body);
  }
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
          const tok = crypto.randomBytes(12).toString("hex");
          p = { id: nextId++, tok, ws, pf: cleanPf(msg.pf), sk: msg.sk | 0, hat: msg.hat | 0, party: null, qroom: null, match: null, slot: -1 };
          players.set(tok, p);
        }
        if (msg.pf) p.pf = cleanPf(msg.pf);
        if (Number.isInteger(msg.sk)) p.sk = msg.sk;
        if (Number.isInteger(msg.hat)) p.hat = msg.hat;
        send(p, { t: "welcome", id: p.id, tok: p.tok });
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
