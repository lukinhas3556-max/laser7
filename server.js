// PUSH BATTLE - servidor autoritativo (salas, física, combate e lasers)
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

/* ================= CONFIGURAÇÃO ================= */
const CFG = {
  TICK: 60,              // simulações por segundo
  SNAP_EVERY: 2,         // envia estado a cada 2 ticks (30 Hz)
  ARENA_R: 11,
  PLAYER_R: 0.6,
  SPEED: 7.5,
  ACCEL: 55,
  AIR_ACCEL: 18,
  GRAVITY: 28,
  JUMP_V: 10,
  DASH_V: 18,
  DASH_TIME: 0.18,
  DASH_CD: 2.0,
  PUNCH_CD: 3.7,         // exatamente 3,7 s
  PUNCH_WINDUP: 0.08,
  PUNCH_ACTIVE: 0.14,
  PUNCH_RANGE: 2.3,
  PUNCH_ARC: 0.45,       // cosseno do meio-ângulo (~63°)
  PCT_GAIN: 20,
  LASER_PCT: 45,
  PUNCH_FORCE: 19,
  PUNCH_LIFT: 5,
  LASER_FORCE: 16,
  LASER_LIVES: 2,        // o 2º acerto de laser elimina
  FALL_Y: -7,
  COUNTDOWN: 3
};
const MAX_PLAYERS = 4;
const MAP_COUNT = 3;   // 0 Skybound Passage, 1 Ice World, 2 Space World
const DT = 1 / CFG.TICK;

/* ================= MOVIMENTO =================
   Esta função é enviada também ao navegador (/shared.js), para que a
   previsão do cliente use exatamente a mesma física do servidor. */
function stepPlayer(p, input, dt, C) {
  const dec = k => { p[k] = Math.max(0, p[k] - dt); };
  dec('punchCd'); dec('dashCd'); dec('dashT'); dec('stun'); dec('inv'); dec('punchT');

  let mx = input.x || 0, mz = input.z || 0;
  const len = Math.hypot(mx, mz);
  if (len > 1) { mx /= len; mz /= len; }
  const control = p.alive && !p.falling && p.stun <= 0;

  if (control && len > 0.12) p.face = Math.atan2(mx, mz);

  if (p.dashT <= 0) {
    if (control) {
      // aceleração em direção à velocidade desejada
      const dx = mx * C.SPEED - p.vx, dz = mz * C.SPEED - p.vz;
      const d = Math.hypot(dx, dz);
      const max = (p.grounded ? C.ACCEL : C.AIR_ACCEL) * dt;
      const k = d > max ? max / d : 1;
      p.vx += dx * k; p.vz += dz * k;
    } else {
      // empurrado: perde velocidade aos poucos
      const f = Math.exp(-(p.grounded ? 2.6 : 0.5) * dt);
      p.vx *= f; p.vz *= f;
    }
    p.vy -= C.GRAVITY * dt;
  } else {
    p.vy = 0;
  }

  p.x += p.vx * dt; p.y += p.vy * dt; p.z += p.vz * dt;

  const onPlatform = Math.hypot(p.x, p.z) <= C.ARENA_R + 0.15;
  if (onPlatform && p.y <= 0 && p.y > -0.9) {
    p.y = 0; p.vy = 0; p.grounded = true;
  } else {
    p.grounded = false;
  }
  if (p.y <= -0.9) {
    p.falling = true;
    // não atravessa a lateral da plataforma de volta para dentro
    const r = Math.hypot(p.x, p.z), min = C.ARENA_R + C.PLAYER_R;
    if (r < min && r > 0) { p.x *= min / r; p.z *= min / r; }
  }
}

function doJump(p, C) {
  if (!p.alive || p.falling || p.stun > 0 || !p.grounded) return false;
  p.vy = C.JUMP_V; p.grounded = false; return true;
}

function doDash(p, input, C) {
  if (!p.alive || p.falling || p.stun > 0 || p.dashCd > 0) return false;
  let mx = input.x || 0, mz = input.z || 0;
  const len = Math.hypot(mx, mz);
  if (len > 0.12) { mx /= len; mz /= len; p.face = Math.atan2(mx, mz); }
  else { mx = Math.sin(p.face); mz = Math.cos(p.face); }
  p.vx = mx * C.DASH_V; p.vz = mz * C.DASH_V; p.vy = 0;
  p.dashT = C.DASH_TIME; p.dashCd = C.DASH_CD;
  return true;
}

/* ================= LASERS =================
   Cada laser é um segmento: centro (cx,cz), ângulo, comprimento e altura.
   Baixos podem ser pulados; altos são curtos e precisam ser contornados. */
const rand = (a, b) => a + Math.random() * (b - a);

function createLaser(id, elapsed) {
  const speedMul = Math.min(2.4, 1 + elapsed / 60);
  const R = CFG.ARENA_R;
  // todo laser é uma faixa no chão: nasce num lado da arena e cruza em linha reta até o outro
  const l = { id, age: 0, warn: Math.max(0.55, 1.0 - elapsed / 200), y0: 0.2, y1: 0.7, spin: 0, type: 'sweep' };
  const dir = rand(0, Math.PI * 2);
  const speed = rand(5.5, 7) * speedMul;
  l.cx = -Math.cos(dir) * (R + 1); l.cz = -Math.sin(dir) * (R + 1);
  l.vx = Math.cos(dir) * speed; l.vz = Math.sin(dir) * speed;
  l.ang = dir + Math.PI / 2;
  l.len = R * 2.6;
  l.life = (2 * R + 3) / speed + l.warn;
  return l;
}

function stepLaser(l, dt) {
  l.age += dt;
  if (l.age < l.warn) return;   // aviso: aparece fraco e ainda não machuca
  l.cx += l.vx * dt; l.cz += l.vz * dt; l.ang += l.spin * dt;
  if (l.type === 'wall') {
    const r = Math.hypot(l.cx, l.cz);
    if (r > CFG.ARENA_R) {
      const nx = l.cx / r, nz = l.cz / r, dot = l.vx * nx + l.vz * nz;
      if (dot > 0) { l.vx -= 2 * dot * nx; l.vz -= 2 * dot * nz; }
    }
  }
}

function laserHits(l, p) {
  if (l.age < l.warn) return false;
  if (p.y > l.y1 || p.y + 1.7 < l.y0) return false;
  const ux = Math.cos(l.ang), uz = Math.sin(l.ang), h = l.len / 2;
  const t = Math.max(-h, Math.min(h, (p.x - l.cx) * ux + (p.z - l.cz) * uz));
  return Math.hypot(p.x - l.cx - ux * t, p.z - l.cz - uz * t) < CFG.PLAYER_R * 0.75 + 0.08;
}

/* ================= SALA E PARTIDA ================= */
const rooms = new Map();
let nextId = 1;

function makeCode() {
  const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let code;
  do { code = Array.from({ length: 5 }, () => chars[crypto.randomInt(chars.length)]).join(''); }
  while (rooms.has(code));
  return code;
}

function send(ws, msg) {
  if (ws && ws.readyState === 1) ws.send(JSON.stringify(msg));
}

class Room {
  constructor(code) {
    this.code = code;
    this.players = new Map();
    this.hostId = null;
    this.state = 'lobby';       // lobby | countdown | playing | ended
    this.lasers = [];
    this.events = [];
    this.tick = 0;
    this.time = 0;
    this.countdown = 0;
    this.nextLaser = 0;
    this.laserId = 1;
    this.map = 0;            // mapa escolhido pelo líder
    this.picking = false;    // líder está na tela de seleção
  }

  broadcast(msg) {
    const data = JSON.stringify(msg);
    for (const p of this.players.values()) if (p.ws.readyState === 1) p.ws.send(data);
  }

  sendLobby() {
    this.broadcast({
      t: 'lobby', code: this.code, hostId: this.hostId, state: this.state, map: this.map, picking: this.picking,
      players: [...this.players.values()].map(p => ({ id: p.id, name: p.name, color: p.color }))
    });
  }

  add(ws, name) {
    const used = new Set([...this.players.values()].map(p => p.color));
    const color = [0, 1, 2, 3].find(c => !used.has(c));
    const p = { id: nextId++, ws, name, color, input: { x: 0, z: 0 }, seq: 0 };
    this.resetPlayer(p, color);
    this.players.set(p.id, p);
    if (!this.hostId) this.hostId = p.id;
    return p;
  }

  remove(id) {
    this.players.delete(id);
    if (!this.players.size) { rooms.delete(this.code); return; }
    if (this.hostId === id) { this.hostId = this.players.keys().next().value; this.picking = false; }
    this.sendLobby();
    this.checkEnd();
  }

  resetPlayer(p, slot) {
    const a = slot * Math.PI / 2;
    Object.assign(p, {
      x: Math.cos(a) * 6, y: 0, z: Math.sin(a) * 6, vx: 0, vy: 0, vz: 0,
      face: Math.atan2(-Math.cos(a), -Math.sin(a)), grounded: true,
      alive: true, falling: false, lives: CFG.LASER_LIVES, pct: 0, ko: false,
      punchCd: 0, dashCd: 0, dashT: 0, stun: 0, inv: 0, punchT: 0,
      punchHit: new Set(), wantJump: false, wantDash: false, wantPunch: false
    });
    p.input = { x: 0, z: 0 };
  }

  start() {
    this.picking = false;
    this.state = 'countdown';
    this.countdown = CFG.COUNTDOWN;
    this.time = 0;
    this.lasers = [];
    this.events = [];
    this.nextLaser = 1.2;
    let i = 0;
    // 2 jogadores começam frente a frente
    const slots = this.players.size === 2 ? [0, 2] : [0, 1, 2, 3];
    for (const p of this.players.values()) this.resetPlayer(p, slots[i++]);
    this.sendLobby();
    this.broadcast({ t: 'start', map: this.map }); // todos recebem o mesmo mapa
  }

  alivePlayers() { return [...this.players.values()].filter(p => p.alive); }

  eliminate(p, cause) {
    if (!p.alive) return;
    p.alive = false; p.pct = 0;
    this.events.push({ e: 'out', id: p.id, cause });
  }

  checkEnd() {
    if (this.state !== 'playing' && this.state !== 'countdown') return;
    const alive = this.alivePlayers();
    if (alive.length > 1) return;
    this.state = 'ended';
    this.broadcast(this.snapshot());
    this.broadcast({ t: 'end', winnerId: alive[0] ? alive[0].id : null, time: this.time });
    this.sendLobby();
  }

  update() {
    this.tick++;
    if (this.state === 'countdown') {
      this.countdown -= DT;
      if (this.countdown <= 0) this.state = 'playing';
    } else if (this.state === 'playing') {
      this.simulate();
    } else return;

    if (this.tick % CFG.SNAP_EVERY === 0) {
      this.broadcast(this.snapshot());
      this.events = [];
    }
    if (this.state === 'playing') this.checkEnd();
  }

  simulate() {
    this.time += DT;
    const all = [...this.players.values()];

    for (const p of all) {
      if (p.wantJump && doJump(p, CFG)) this.events.push({ e: 'jump', id: p.id });
      if (p.wantDash && doDash(p, p.input, CFG)) this.events.push({ e: 'dash', id: p.id });
      const punch = p.wantPunch;
      p.wantJump = p.wantDash = p.wantPunch = false;
      stepPlayer(p, p.input, DT, CFG);
      // margem de 1 ms evita erro de arredondamento no cooldown
      if (punch && p.alive && !p.falling && p.stun <= 0 && p.punchCd <= 0.001) {
        p.punchCd = CFG.PUNCH_CD;
        p.punchT = CFG.PUNCH_WINDUP + CFG.PUNCH_ACTIVE;
        p.punchHit = new Set();
        this.events.push({ e: 'punch', id: p.id });
      }
    }

    // socos: área de colisão em cone à frente do personagem
    for (const a of all) {
      if (!a.alive || a.stun > 0 || a.punchT <= 0 || a.punchT > CFG.PUNCH_ACTIVE) continue;
      const fx = Math.sin(a.face), fz = Math.cos(a.face);
      for (const b of all) {
        if (a === b || !b.alive || b.falling || b.ko || a.punchHit.has(b.id)) continue;
        const dx = b.x - a.x, dz = b.z - a.z, d = Math.hypot(dx, dz);
        if (d > CFG.PUNCH_RANGE || Math.abs(b.y - a.y) > 1.5) continue;
        if (d > 0.001 && (dx * fx + dz * fz) / d < CFG.PUNCH_ARC) continue;
        a.punchHit.add(b.id);
        // impacto: cada soco soma %; quanto maior a %, mais longe voa. Com 100%, o próximo soco é nocaute
        const ko = b.pct >= 100;
        b.pct = Math.min(100, b.pct + CFG.PCT_GAIN);
        if (!ko) {
          const k = b.pct;
          b.vx = fx * (12 + k * 0.13); b.vz = fz * (12 + k * 0.13); b.vy = 5 + k * 0.03;
          b.stun = 0.45 + k * 0.003;
        } else {
          const r = Math.hypot(b.x, b.z) || 1, w = Math.min(1, r / (CFG.ARENA_R * 0.5)) * 1.2;
          let ux = fx + b.x / r * w, uz = fz + b.z / r * w;
          const nn = Math.hypot(ux, uz) || 1; ux /= nn; uz /= nn;
          const bb = b.x * ux + b.z * uz, cc = b.x * b.x + b.z * b.z - CFG.ARENA_R * CFG.ARENA_R;
          const toEdge = -bb + Math.sqrt(Math.max(0, bb * bb - cc));
          // voa muito alto e longe: cai bem além da borda e não consegue mais voltar (sem controle)
          const vy = 26, T = 2 * vy / CFG.GRAVITY;
          const drag = (1 - Math.exp(-0.5 * T)) / (0.5 * T);   // perda de velocidade no ar
          const sp = Math.max(24, (toEdge + 16) / (T * drag));
          b.vx = ux * sp; b.vz = uz * sp; b.vy = vy; b.stun = 99; b.ko = true;
        }
        b.dashT = 0; b.grounded = false;
        this.events.push({ e: 'hit', id: b.id, by: a.id, x: b.x, y: b.y + 1, z: b.z, pct: b.pct, ko: ko || undefined });
      }
    }

    // colisão entre jogadores
    for (let i = 0; i < all.length; i++) {
      for (let j = i + 1; j < all.length; j++) {
        const a = all[i], b = all[j];
        if (!a.alive || !b.alive || Math.abs(a.y - b.y) > 1.5) continue;
        let dx = b.x - a.x, dz = b.z - a.z, d = Math.hypot(dx, dz);
        const min = CFG.PLAYER_R * 2;
        if (d >= min) continue;
        if (d < 0.001) { dx = 1; dz = 0; d = 1; }
        const push = (min - Math.min(d, min)) / 2;
        a.x -= dx / d * push; a.z -= dz / d * push;
        b.x += dx / d * push; b.z += dz / d * push;
      }
    }

    // lasers: surgem e somem continuamente, cada vez mais rápidos
    this.nextLaser -= DT;
    const maxLasers = Math.min(6, 2 + Math.floor(this.time / 20));
    if (this.nextLaser <= 0 && this.lasers.length < maxLasers) {
      this.lasers.push(createLaser(this.laserId++, this.time));
      this.nextLaser = Math.max(0.55, 1.7 - this.time / 60) * rand(0.7, 1.3);
    }
    for (const l of this.lasers) stepLaser(l, DT);
    this.lasers = this.lasers.filter(l => l.age < l.life);

    for (const p of all) {
      if (!p.alive) continue;
      if (p.inv <= 0 && !p.falling) {
        const l = this.lasers.find(l => laserHits(l, p));
        if (l) {
          // laser só empurra e soma %; quem derruba é a queda da arena
          p.pct = Math.min(100, p.pct + CFG.LASER_PCT);
          p.inv = 1.0; p.stun = 0.5; p.dashT = 0; p.punchT = 0;
          // joga o jogador para longe do feixe
          let nx = -Math.sin(l.ang), nz = Math.cos(l.ang);
          if ((p.x - l.cx) * nx + (p.z - l.cz) * nz < 0) { nx = -nx; nz = -nz; }
          const f = CFG.LASER_FORCE * (0.6 + p.pct * 0.006);
          p.vx = nx * f; p.vz = nz * f; p.vy = 5; p.grounded = false;
          this.events.push({ e: 'zap', id: p.id, x: p.x, y: p.y + 0.8, z: p.z });
        }
      }
      if (p.y < CFG.FALL_Y) this.eliminate(p, 'fall');
    }
  }

  snapshot() {
    const n = v => Math.round(v * 1000) / 1000;
    return {
      t: 's', state: this.state, time: n(this.time), count: n(Math.max(0, this.countdown)),
      p: [...this.players.values()].map(p => ({
        id: p.id, x: n(p.x), y: n(p.y), z: n(p.z), vx: n(p.vx), vy: n(p.vy), vz: n(p.vz),
        face: n(p.face), grounded: p.grounded, alive: p.alive, falling: p.falling, lives: p.lives, pct: p.pct, ko: p.ko || undefined,
        punchCd: n(p.punchCd), dashCd: n(p.dashCd), dashT: n(p.dashT), stun: n(p.stun),
        inv: n(p.inv), punchT: n(p.punchT), seq: p.seq
      })),
      l: this.lasers.map(l => ({
        id: l.id, x: n(l.cx), z: n(l.cz), a: n(l.ang), len: n(l.len), y0: l.y0, y1: l.y1,
        on: l.age >= l.warn, type: l.type
      })),
      ev: this.events
    };
  }
}

/* ================= APP (PWA / APK) ================= */
const zlib = require('zlib');

function crc32(buf) {
  let c = 0xffffffff;
  for (const b of buf) {
    c ^= b;
    for (let i = 0; i < 8; i++) c = (c >>> 1) ^ (0xedb88320 & -(c & 1));
  }
  return (c ^ 0xffffffff) >>> 0;
}

// ícone do app (luva de boxe) gerado pelo próprio servidor, sem arquivos extras
function makeIcon(size) {
  const raw = Buffer.alloc(size * (size * 3 + 1));
  const circle = (x, y, cx, cy, r) => Math.hypot(x - cx, y - cy) < r;
  for (let j = 0; j < size; j++) {
    for (let i = 0; i < size; i++) {
      const x = i / size, y = j / size;
      let c = [18, 10, 46];
      if (circle(x, y, 0.5, 0.5, 0.39)) c = [91, 69, 176];
      if (circle(x, y, 0.52, 0.43, 0.21) || circle(x, y, 0.34, 0.50, 0.10) ||
          (x > 0.38 && x < 0.68 && y > 0.45 && y < 0.66)) c = [224, 36, 94];
      if (x > 0.37 && x < 0.69 && y > 0.66 && y < 0.76) c = [255, 255, 255];
      raw.set(c, j * (size * 3 + 1) + 1 + i * 3);
    }
  }
  const chunk = (type, data) => {
    const body = Buffer.concat([Buffer.from(type), data]);
    const len = Buffer.alloc(4), crc = Buffer.alloc(4);
    len.writeUInt32BE(data.length);
    crc.writeUInt32BE(crc32(body));
    return Buffer.concat([len, body, crc]);
  };
  const head = Buffer.alloc(13);
  head.writeUInt32BE(size, 0);
  head.writeUInt32BE(size, 4);
  head[8] = 8; head[9] = 2;
  return Buffer.concat([Buffer.from('89504e470d0a1a0a', 'hex'),
    chunk('IHDR', head), chunk('IDAT', zlib.deflateSync(raw)), chunk('IEND', Buffer.alloc(0))]);
}

// se existirem icon-192.png / icon-512.png ao lado do server.js, eles são a logo; senão usa a gerada
const loadIcon = n => { try { return fs.readFileSync(path.join(__dirname, 'icon-' + n + '.png')); } catch { return makeIcon(n); } };
const icons = { '/icon-192.png': loadIcon(192), '/icon-512.png': loadIcon(512) };

const MANIFEST = JSON.stringify({
  id: '/', name: 'PUSH BATTLE', short_name: 'PUSH BATTLE',
  description: 'Jogo multiplayer 3D: empurre os adversários para fora da arena.',
  lang: 'pt-BR', start_url: '/', scope: '/',
  display: 'fullscreen', orientation: 'landscape',
  background_color: '#120a2e', theme_color: '#120a2e', categories: ['games'],
  icons: ['192', '512'].flatMap(s => ['any', 'maskable'].map(purpose =>
    ({ src: `/icon-${s}.png`, sizes: `${s}x${s}`, type: 'image/png', purpose })))
});

// o jogo é online: o service worker só mostra um aviso quando não há internet
const SW = `self.addEventListener('fetch', e => {
  if (e.request.mode === 'navigate') e.respondWith(fetch(e.request).catch(() =>
    new Response('Sem internet. Conecte-se e abra o jogo de novo.',
      { headers: { 'Content-Type': 'text/plain; charset=utf-8' } })));
});`;

function servePwa(url, res) {
  const reply = (type, body) => { res.writeHead(200, { 'Content-Type': type }); res.end(body); return true; };
  if (url === '/manifest.json') return reply('application/manifest+json; charset=utf-8', MANIFEST);
  if (url === '/sw.js') return reply('text/javascript; charset=utf-8', SW);
  if (icons[url]) return reply('image/png', icons[url]);
  if (url === '/.well-known/assetlinks.json') {
    // coloque na mesma pasta o assetlinks.json que vem no ZIP do PWABuilder
    const file = path.join(__dirname, 'assetlinks.json');
    if (fs.existsSync(file)) return reply('application/json', fs.readFileSync(file));
  }
  return false;
}

/* ================= HTTP ================= */
const shared = () =>
  `window.CFG=${JSON.stringify(CFG)};\n${stepPlayer}\n${doJump}\n${doDash}\n`;

/* ================= VERSÃO DO JOGO =================
   A versão é calculada a partir dos próprios arquivos (Index.html + server.js).
   Sempre que você publicar uma mudança, ela muda sozinha e o jogo avisa os jogadores. */
let build = { key: '', v: '', html: null };
function currentBuild() {
  const file = ['Index.html', 'index.html', 'public/Index.html', 'public/index.html']
    .map(f => path.join(__dirname, f)).find(f => fs.existsSync(f));
  if (!file) return null;
  const key = fs.statSync(file).mtimeMs + ':' + fs.statSync(__filename).mtimeMs;
  if (build.key !== key) {
    const html = fs.readFileSync(file, 'utf8');
    const v = crypto.createHash('sha1').update(html).update(fs.readFileSync(__filename)).digest('hex').slice(0, 10);
    build = { key, v, html: Buffer.from(html.replace('</head>', `<meta name="pb-version" content="${v}">\n</head>`)) };
  }
  return build;
}

const server = http.createServer((req, res) => {
  const url = req.url.split('?')[0];
  if (servePwa(url, res)) return;
  if (url === '/shared.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-store' });
    return res.end(shared());
  }
  if (url === '/' || url.toLowerCase() === '/index.html') {
    // aceita Index.html ou index.html (na mesma pasta ou em /public)
    const b = currentBuild();
    if (b) {
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store', 'Content-Length': b.html.length });
      return res.end(b.html);
    }
  }
  if (url === '/version.json') {
    const b = currentBuild();
    res.writeHead(200, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store' });
    return res.end(JSON.stringify({ v: b ? b.v : null }));
  }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Não encontrado');
});

/* ================= WEBSOCKET ================= */
const wss = new WebSocketServer({ server, maxPayload: 2048 });

/* ================= SEGURANÇA ================= */
// O servidor é quem manda: posição, pulo, dash, soco e recarga são calculados aqui,
// então um cliente adulterado não consegue andar mais rápido nem socar sem esperar.
// Estas travas protegem contra spam/flood, adivinhar códigos de sala e nomes maliciosos.
const MAX_CONN_PER_IP = 12, MAX_ROOMS = 400;
const ipConns = new Map(), ipEvents = new Map();
const clientIp = req => String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '?').split(',')[0].trim();
function allow(ip, kind, max, windowMs) {
  const k = ip + ':' + kind, now = Date.now();
  const a = (ipEvents.get(k) || []).filter(t => now - t < windowMs);
  if (a.length >= max) { ipEvents.set(k, a); return false; }
  a.push(now); ipEvents.set(k, a); return true;
}
setInterval(() => {
  const now = Date.now();
  for (const [k, a] of ipEvents) if (!a.length || now - a[a.length - 1] > 120000) ipEvents.delete(k);
}, 60000).unref();
const cleanName = v => [...String(v ?? '').normalize('NFC')
  .replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>&"'`\\]/g, '')
  .replace(/\s+/g, ' ').trim()].slice(0, 12).join('') || 'Jogador';

wss.on('connection', (ws, req) => {
  const ip = clientIp(req);
  const open = ipConns.get(ip) || 0;
  if (open >= MAX_CONN_PER_IP) return ws.close(1013, 'muitas conexões');
  ipConns.set(ip, open + 1);
  ws.on('close', () => { const n = (ipConns.get(ip) || 1) - 1; n > 0 ? ipConns.set(ip, n) : ipConns.delete(ip); });
  let tokens = 150, lastTok = Date.now(), strikes = 0;   // limite de mensagens por segundo
  let room = null, me = null;
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('error', () => {});

  const leave = () => {
    if (room && me) room.remove(me.id);
    room = me = null;
  };

  const join = (r, name) => {
    room = r;
    me = r.add(ws, name);
    send(ws, { t: 'joined', id: me.id, code: r.code });
    r.sendLobby();
  };

  ws.on('message', raw => {
    const nowT = Date.now();
    tokens = Math.min(150, tokens + (nowT - lastTok) * 0.1); lastTok = nowT;   // 100 msgs/s
    if (tokens < 1) { if (++strikes > 300) ws.terminate(); return; }
    tokens--;
    let m;
    try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m !== 'object' || typeof m.t !== 'string') return;
    const name = cleanName(m.name);

    if (m.t === 'create') {
      if (rooms.size >= MAX_ROOMS || !allow(ip, 'create', 6, 60000)) return send(ws, { t: 'error', msg: 'Muitas salas criadas. Espere um pouco.' });
      leave();
      const code = makeCode();
      const r = new Room(code);
      rooms.set(code, r);
      join(r, name);
    } else if (m.t === 'join') {
      if (!allow(ip, 'join', 30, 60000)) return send(ws, { t: 'error', msg: 'Muitas tentativas. Espere um pouco.' });
      leave();
      const r = rooms.get(String(m.code || '').trim().toUpperCase());
      if (!r) return send(ws, { t: 'error', msg: 'Sala não encontrada.' });
      if (r.players.size >= MAX_PLAYERS) return send(ws, { t: 'error', msg: 'Sala cheia (máximo 4).' });
      if (r.state === 'playing' || r.state === 'countdown')
        return send(ws, { t: 'error', msg: 'A partida já começou.' });
      join(r, name);
    } else if (m.t === 'ping') {
      send(ws, { t: 'pong', ts: m.ts });
    } else if (!room) {
      return;
    } else if (m.t === 'leave') {
      leave();
    } else if (m.t === 'map') {
      // só o líder escolhe o mapa; os outros recebem a escolha pelo lobby
      if (me.id === room.hostId && (room.state === 'lobby' || room.state === 'ended') &&
          Number.isInteger(m.map) && m.map >= 0 && m.map < MAP_COUNT) { room.map = m.map; room.sendLobby(); }
    } else if (m.t === 'pick') {
      if (me.id === room.hostId && (room.state === 'lobby' || room.state === 'ended')) { room.picking = !!m.on; room.sendLobby(); }
    } else if (m.t === 'start') {
      if (me.id === room.hostId && room.players.size >= 2 &&
          (room.state === 'lobby' || room.state === 'ended')) room.start();
    } else if (m.t === 'input') {
      const num = v => (Number.isFinite(v) ? Math.max(-1, Math.min(1, v)) : 0);
      me.input = { x: num(m.x), z: num(m.z) };
      me.seq = Number.isFinite(m.seq) ? m.seq : me.seq;
      if (room.state === 'playing') {
        if (m.jump) me.wantJump = true;
        if (m.dash) me.wantDash = true;
        if (m.punch) me.wantPunch = true;
      }
    }
  });

  ws.on('close', leave);
});

/* ================= LOOPS ================= */
function startLoops() {
  let last = Date.now(), acc = 0;
  setInterval(() => {
    const now = Date.now();
    acc = Math.min(0.25, acc + (now - last) / 1000);
    last = now;
    while (acc >= DT) {
      for (const r of rooms.values()) r.update();
      acc -= DT;
    }
  }, 1000 / CFG.TICK / 2);

  // derruba conexões mortas (celular sem sinal, app fechado)
  setInterval(() => {
    for (const ws of wss.clients) {
      if (!ws.isAlive) { ws.terminate(); continue; }
      ws.isAlive = false;
      ws.ping();
    }
  }, 10000);
}

if (require.main === module) {
  const PORT = process.env.PORT || 3000;
  startLoops();
  server.listen(PORT, () => console.log(`PUSH BATTLE rodando em http://localhost:${PORT}`));
}

module.exports = { CFG, Room, rooms, server, startLoops, createLaser, laserHits };
