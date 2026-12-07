// Push Fight - servidor: fila (espera 5s), salas por código e retransmissão do estado da partida.
const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');
const PORT = process.env.PORT || 3000, WAIT = 5000, MAPS = 3, CH = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';

const srv = http.createServer((q, r) => {
  if (q.url === '/health') return r.end('ok');
  fs.readFile(path.join(__dirname, 'index.html'), (e, d) => {
    if (e) { r.writeHead(404); return r.end('index.html não encontrado'); }
    r.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' }); r.end(d);
  });
});
const wss = new WebSocketServer({ server: srv });
let nid = 1; const rooms = new Map(); let queue = [];
const send = (p, o) => { if (p.ws.readyState === 1) p.ws.send(JSON.stringify(o)); };

function bcRoom(r) {
  const ms = r.ms.map(p => ({ id: p.id, sk: p.sk, n: p.n }));
  for (const p of r.ms) send(p, { t: 'room', code: r.code, me: p.id, host: r.ms[0].id, ms });
}
function bcQueue() { for (const p of queue) send(p, { t: 'qn', n: queue.length }); }
function leaveMatch(p) {
  const m = p.match; if (!m) return;
  p.match = null; m.ps = m.ps.filter(o => o !== p);
  for (const o of m.ps) send(o, { t: 'left', slot: p.slot });
}
function leaveRoom(p) {
  const r = p.room; if (!r) return;
  p.room = null; r.ms = r.ms.filter(o => o !== p);
  if (!r.ms.length) rooms.delete(r.code); else bcRoom(r);
}
function leaveQueue(p) { if (queue.includes(p)) { queue = queue.filter(o => o !== p); bcQueue(); } }

// Cria a partida: jogadores reais nos primeiros slots, o restante vira bot (nunca passa de 8).
function makeMatch(list, room) {
  list = list.slice(0, 8);
  for (const p of list) { leaveMatch(p); leaveQueue(p); }
  const map = Math.random() * MAPS | 0, m = { ps: list.slice() };
  const r = list.map((p, i) => ({ sk: p.sk, bot: 0, n: p.n || (room && p === room.ms[0] ? 'LÍDER' : 'J' + (i + 1)) }));
  while (r.length < 8) r.push({ sk: 2, bot: 1, n: null });
  list.forEach((p, i) => { p.match = m; p.slot = i; send(p, { t: 'go', slot: i, m: map, r }); });
}

// Fila: começa quando o jogador mais antigo esperou 5s, ou na hora se houver 8 reais.
setInterval(() => {
  if (!queue.length) return;
  if (queue.length >= 8 || Date.now() - queue[0].qt >= WAIT) { const l = queue.splice(0, 8); makeMatch(l, null); bcQueue(); }
}, 200);

wss.on('connection', ws => {
  const p = { ws, id: nid++, n: '', sk: 2, room: null, match: null, slot: -1, qt: 0 };
  ws.on('message', raw => {
    let d; try { d = JSON.parse(raw); } catch (_) { return; }
    if (d.sk != null && Number.isInteger(d.sk) && d.sk >= 0 && d.sk < 64) p.sk = d.sk;
    if (typeof d.n === 'string') { const n = d.n.replace(/[^\p{L}\p{N} _.-]/gu, '').trim().slice(0, 12); if (n !== p.n) { p.n = n; if (p.room) bcRoom(p.room); } }
    switch (d.t) {
      case 'q': leaveMatch(p); leaveQueue(p); p.qt = Date.now(); queue.push(p); bcQueue(); break;
      case 'cr': { leaveRoom(p); let c; do c = Array.from({ length: 5 }, () => CH[Math.random() * CH.length | 0]).join(''); while (rooms.has(c));
        const r = { code: c, ms: [p] }; rooms.set(c, r); p.room = r; bcRoom(r); break; }
      case 'jn': { const r = rooms.get(String(d.code || '').toUpperCase());
        if (!r) return send(p, { t: 'nf' }); if (r.ms.length >= 8) return send(p, { t: 'full' });
        leaveRoom(p); r.ms.push(p); p.room = r; bcRoom(r); break; }
      case 'sk': if (p.room) bcRoom(p.room); break;
      case 'lv': leaveRoom(p); send(p, { t: 'rx' }); break;
      case 'st': { const r = p.room; if (r && r.ms[0] === p) makeMatch(r.ms, r); break; }
      case 'x': leaveMatch(p); break;
      case 's': case 'h': if (p.match) for (const o of p.match.ps) if (o !== p) o.ws.readyState === 1 && o.ws.send(raw.toString()); break;
    }
  });
  ws.on('close', () => { leaveQueue(p); leaveMatch(p); leaveRoom(p); });
  ws.on('error', () => {});
});
srv.listen(PORT, () => console.log('Push Fight rodando na porta ' + PORT));
