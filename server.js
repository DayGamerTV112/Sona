'use strict';
/*
 * Song Queue — เซิร์ฟเวอร์คิวเพลง YouTube
 * ใช้ Node 18+ ไม่ต้องติดตั้งแพ็กเกจเพิ่ม
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const os = require('os');
const crypto = require('crypto');

const env = process.env;
const PORT = Number(env.PORT || 3000);
const YT_API_KEY = env.YT_API_KEY || '';
const REGION = env.REGION || 'TH';
const ADMIN_KEY = env.ADMIN_KEY || crypto.randomBytes(4).toString('hex');
const PUBLIC_URL = (env.PUBLIC_URL || '').replace(/\/+$/, '');
const TRUST_PROXY = env.TRUST_PROXY === '1';
const COOLDOWN_SEC = Number(env.COOLDOWN_SEC || 60);
const MAX_PER_PERSON = Number(env.MAX_PER_PERSON || 2);
const MAX_QUEUE = Number(env.MAX_QUEUE || 30);
const MAX_MINUTES = Number(env.MAX_MINUTES || 10);
const BLOCKED_WORDS = (env.BLOCKED_WORDS || '')
  .split(',').map((s) => s.trim().toLowerCase()).filter(Boolean);

/* ---------- สถานะ ---------- */
const state = { open: true, nowPlaying: null, queue: [] };
let seq = 0;
const known = new Map();        // videoId -> meta ที่ผ่านการค้นหาแล้ว (ใช้กันการยิงรหัสวิดีโอมั่ว)
const searchCache = new Map();  // คำค้น -> { at, results }
const lastReq = new Map();      // c:<clientId> / i:<ip> -> เวลาที่ขอล่าสุด
const searchHits = new Map();   // ip -> [เวลา]
const clients = new Set();      // SSE connections

const pub = (it) => it && {
  id: it.id, videoId: it.videoId, title: it.title,
  channel: it.channel, thumb: it.thumb, seconds: it.seconds,
};
const publicState = () => ({
  open: state.open,
  nowPlaying: pub(state.nowPlaying),
  queue: state.queue.map(pub),
});

function broadcast() {
  const data = `data: ${JSON.stringify(publicState())}\n\n`;
  for (const res of clients) res.write(data);
}
function advance() {
  state.nowPlaying = state.queue.shift() || null;
  broadcast();
}

/* ---------- ตัวช่วย ---------- */
function json(res, status, obj) {
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(JSON.stringify(obj));
}
const fail = (res, status, error, message) => json(res, status, { error, message });

function clientIp(req) {
  if (TRUST_PROXY) {
    const f = req.headers['x-forwarded-for'];
    if (f) return String(f).split(',')[0].trim();
  }
  return req.socket.remoteAddress || '';
}

function isAdmin(req) {
  const a = Buffer.from(String(req.headers['x-admin-key'] || ''));
  const b = Buffer.from(ADMIN_KEY);
  return a.length === b.length && crypto.timingSafeEqual(a, b);
}

function readBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on('data', (c) => {
      size += c.length;
      if (size > 10000) {
        reject(Object.assign(new Error('too_big'), { status: 413 }));
        req.destroy();
        return;
      }
      chunks.push(c);
    });
    req.on('end', () => {
      try { resolve(chunks.length ? JSON.parse(Buffer.concat(chunks).toString()) : {}); }
      catch { reject(Object.assign(new Error('bad_json'), { status: 400 })); }
    });
    req.on('error', reject);
  });
}

function lanIp() {
  for (const list of Object.values(os.networkInterfaces())) {
    for (const n of list || []) {
      if ((n.family === 'IPv4' || n.family === 4) && !n.internal) return n.address;
    }
  }
  return null;
}

function config(req) {
  const host = req.headers.host || '';
  const proto = (TRUST_PROXY && req.headers['x-forwarded-proto']) || 'http';
  let base;
  if (PUBLIC_URL) base = PUBLIC_URL;
  else if (!/^(localhost|127\.|\[::1\])/.test(host)) base = `${proto}://${host}`;
  else base = `http://${lanIp() || host}${lanIp() ? ':' + PORT : ''}`;
  return {
    publicUrl: base,
    canSearch: !!YT_API_KEY,
    cooldownSec: COOLDOWN_SEC,
    maxPerPerson: MAX_PER_PERSON,
    maxMinutes: MAX_MINUTES,
  };
}

/* ---------- YouTube ---------- */
const ID_RE = /^[\w-]{11}$/;

function parseVideoId(text) {
  let u;
  try { u = new URL(/^https?:\/\//i.test(text) ? text : 'https://' + text); } catch { return null; }
  const host = u.hostname.replace(/^(www|m|music)\./, '');
  let id = null;
  if (host === 'youtu.be') id = u.pathname.slice(1).split('/')[0];
  else if (host === 'youtube.com') {
    id = u.searchParams.get('v');
    if (!id) {
      const m = /^\/(?:shorts|embed|live)\/([\w-]{11})/.exec(u.pathname);
      if (m) id = m[1];
    }
  }
  return id && ID_RE.test(id) ? id : null;
}

function parseDuration(iso) {
  const m = /^P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?)?$/.exec(iso || '');
  if (!m) return 0;
  return (+m[1] || 0) * 86400 + (+m[2] || 0) * 3600 + (+m[3] || 0) * 60 + (+m[4] || 0);
}

function makeMeta(videoId, title, channel, seconds) {
  return {
    videoId,
    title: String(title || '(ไม่มีชื่อ)').slice(0, 150),
    channel: String(channel || '').slice(0, 80),
    thumb: `https://i.ytimg.com/vi/${videoId}/mqdefault.jpg`,
    seconds: seconds || 0,
  };
}

async function fetchJson(url) {
  const r = await fetch(url, { signal: AbortSignal.timeout(8000) });
  if (!r.ok) throw Object.assign(new Error('http_' + r.status), { status: r.status });
  return r.json();
}

async function lookupVideos(ids) {
  if (!ids.length) return [];
  if (YT_API_KEY) {
    const sp = new URLSearchParams({ part: 'snippet,contentDetails,status', id: ids.join(','), key: YT_API_KEY });
    const data = await fetchJson('https://www.googleapis.com/youtube/v3/videos?' + sp);
    const byId = new Map((data.items || []).map((v) => [v.id, v]));
    return ids.map((id) => byId.get(id)).filter(Boolean)
      .filter((v) => (!v.status || v.status.embeddable !== false)
        && (!v.snippet || v.snippet.liveBroadcastContent === 'none'))
      .map((v) => makeMeta(v.id, v.snippet.title, v.snippet.channelTitle,
        parseDuration(v.contentDetails && v.contentDetails.duration)));
  }
  // ไม่มี API key: ใช้ oEmbed (ไม่มีความยาวเพลง) รองรับเฉพาะการวางลิงก์
  const settled = await Promise.allSettled(ids.map(async (id) => {
    const o = await fetchJson('https://www.youtube.com/oembed?format=json&url='
      + encodeURIComponent('https://www.youtube.com/watch?v=' + id));
    return makeMeta(id, o.title, o.author_name, 0);
  }));
  return settled.filter((s) => s.status === 'fulfilled').map((s) => s.value);
}

async function apiSearch(q) {
  const sp = new URLSearchParams({
    part: 'snippet', type: 'video', videoEmbeddable: 'true', safeSearch: 'moderate',
    maxResults: '12', regionCode: REGION, q, key: YT_API_KEY,
  });
  const data = await fetchJson('https://www.googleapis.com/youtube/v3/search?' + sp);
  const ids = (data.items || []).map((i) => i.id && i.id.videoId).filter(Boolean);
  return lookupVideos(ids);
}

function isBlocked(m) {
  const t = (m.title + ' ' + m.channel).toLowerCase();
  return BLOCKED_WORDS.some((w) => t.includes(w));
}
const isAllowed = (m) => !isBlocked(m) && (!m.seconds || m.seconds <= MAX_MINUTES * 60);

function remember(m) {
  known.set(m.videoId, m);
  if (known.size > 1000) known.delete(known.keys().next().value);
}

function allowSearch(ip) {
  const now = Date.now();
  const arr = (searchHits.get(ip) || []).filter((t) => now - t < 60000);
  if (arr.length >= 20) { searchHits.set(ip, arr); return false; }
  arr.push(now);
  searchHits.set(ip, arr);
  return true;
}

/* ---------- handlers ---------- */
async function handleSearch(req, res, url) {
  const q = (url.searchParams.get('q') || '').trim().slice(0, 200);
  if (!q) return fail(res, 400, 'empty', 'พิมพ์ชื่อเพลงก่อนนะ');
  if (!allowSearch(clientIp(req))) return fail(res, 429, 'rate', 'ค้นหาถี่เกินไป รอสักครู่นะ');

  const id = parseVideoId(q);
  if (!id && !YT_API_KEY) {
    return fail(res, 501, 'no_key', 'ยังค้นหาด้วยชื่อไม่ได้ ตอนนี้วางลิงก์ YouTube แทนได้เลย');
  }
  const cacheKey = id ? 'id:' + id : 'q:' + q.toLowerCase();
  const hit = searchCache.get(cacheKey);
  if (hit && Date.now() - hit.at < 10 * 60 * 1000) return json(res, 200, { results: hit.results });

  let results;
  try {
    results = id ? await lookupVideos([id]) : await apiSearch(q);
  } catch (e) {
    if (e.status === 403) return fail(res, 502, 'quota', 'โควตาค้นหาวันนี้เต็มแล้ว ลองวางลิงก์ YouTube แทนนะ');
    return fail(res, 502, 'upstream', 'ค้นหาไม่สำเร็จ ลองใหม่อีกครั้ง');
  }
  results = results.filter(isAllowed);
  results.forEach(remember);
  searchCache.set(cacheKey, { at: Date.now(), results });
  if (searchCache.size > 200) searchCache.delete(searchCache.keys().next().value);
  json(res, 200, { results });
}

async function handleRequest(req, res) {
  const body = await readBody(req);
  const videoId = String(body.videoId || '');
  const clientId = String(body.clientId || '');
  const ip = clientIp(req);

  if (!state.open) return fail(res, 403, 'closed', 'ตอนนี้ปิดรับขอเพลงชั่วคราว');
  if (!/^[\w-]{8,64}$/.test(clientId)) return fail(res, 400, 'bad_client', 'รีเฟรชหน้าแล้วลองใหม่นะ');
  const meta = known.get(videoId);
  if (!meta) return fail(res, 400, 'unknown', 'ไม่พบเพลงนี้ ลองค้นหาใหม่อีกครั้ง');
  if (state.queue.length >= MAX_QUEUE) return fail(res, 429, 'full', 'คิวเต็มแล้ว รอให้เพลงเล่นจบก่อนนะ');
  if ((state.nowPlaying && state.nowPlaying.videoId === videoId)
      || state.queue.some((q) => q.videoId === videoId)) {
    return fail(res, 409, 'dup', 'เพลงนี้อยู่ในคิวแล้ว');
  }
  const mine = state.queue.filter((q) => q.clientId === clientId || q.ip === ip).length;
  if (mine >= MAX_PER_PERSON) {
    return fail(res, 429, 'limit', `ขอได้ครั้งละ ${MAX_PER_PERSON} เพลง รอให้เพลงของคุณเล่นก่อนนะ`);
  }
  const now = Date.now();
  const last = Math.max(lastReq.get('c:' + clientId) || 0, lastReq.get('i:' + ip) || 0);
  const wait = Math.ceil((last + COOLDOWN_SEC * 1000 - now) / 1000);
  if (wait > 0) return fail(res, 429, 'cooldown', `ขอเพลงถี่ไป รออีก ${wait} วินาที`);

  state.queue.push({ ...meta, id: ++seq, clientId, ip });
  lastReq.set('c:' + clientId, now);
  lastReq.set('i:' + ip, now);
  const position = state.nowPlaying ? state.queue.length : 0; // 0 = เล่นเลย
  if (!state.nowPlaying) advance(); else broadcast();
  json(res, 200, { ok: true, position });
}

function handleAdmin(p, body, res) {
  if (p === '/api/admin/next') {
    if (body.expect != null && (!state.nowPlaying || state.nowPlaying.id !== body.expect)) {
      return json(res, 200, { ok: true, ignored: true });
    }
    advance();
    return json(res, 200, { ok: true });
  }
  if (p === '/api/admin/remove') {
    const i = state.queue.findIndex((q) => q.id === body.id);
    if (i >= 0) { state.queue.splice(i, 1); broadcast(); }
    return json(res, 200, { ok: true });
  }
  if (p === '/api/admin/open') {
    state.open = !!body.open;
    broadcast();
    return json(res, 200, { ok: true });
  }
  if (p === '/api/admin/clear') {
    state.queue = [];
    broadcast();
    return json(res, 200, { ok: true });
  }
  return fail(res, 404, 'not_found', 'ไม่พบคำสั่งนี้');
}

function sse(req, res) {
  res.writeHead(200, {
    'Content-Type': 'text/event-stream',
    'Cache-Control': 'no-cache',
    Connection: 'keep-alive',
    'X-Accel-Buffering': 'no',
  });
  res.write('retry: 2000\n\n');
  res.write(`data: ${JSON.stringify(publicState())}\n\n`);
  clients.add(res);
  req.on('close', () => clients.delete(res));
}

function sendFile(res, name) {
  fs.readFile(path.join(__dirname, name), (err, buf) => {
    if (err) return fail(res, 404, 'not_found', 'ไม่พบหน้านี้');
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
    res.end(buf);
  });
}

/* ---------- เซิร์ฟเวอร์ ---------- */
const server = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://localhost');
    const p = url.pathname;
    if (req.method === 'GET') {
      if (p === '/') return sendFile(res, 'request.html');
      if (p === '/player') return sendFile(res, 'player.html');
      if (p === '/api/state') return json(res, 200, publicState());
      if (p === '/api/config') return json(res, 200, config(req));
      if (p === '/api/events') return sse(req, res);
      if (p === '/api/search') return await handleSearch(req, res, url);
      if (p === '/api/admin/check') {
        return isAdmin(req) ? json(res, 200, { ok: true }) : fail(res, 401, 'unauthorized', 'รหัสไม่ถูกต้อง');
      }
    } else if (req.method === 'POST') {
      if (p === '/api/request') return await handleRequest(req, res);
      if (p.startsWith('/api/admin/')) {
        if (!isAdmin(req)) return fail(res, 401, 'unauthorized', 'รหัสไม่ถูกต้อง');
        return handleAdmin(p, await readBody(req), res);
      }
    }
    fail(res, 404, 'not_found', 'ไม่พบหน้านี้');
  } catch (e) {
    if (!res.headersSent) fail(res, e.status || 500, 'error', 'เกิดข้อผิดพลาด ลองใหม่อีกครั้ง');
  }
});

setInterval(() => {
  for (const res of clients) res.write(': ping\n\n');
}, 25000).unref();

setInterval(() => {
  const now = Date.now();
  for (const [k, t] of lastReq) if (now - t > COOLDOWN_SEC * 1000) lastReq.delete(k);
  for (const [k, arr] of searchHits) if (!arr.some((t) => now - t < 60000)) searchHits.delete(k);
}, 10 * 60 * 1000).unref();

server.listen(PORT, () => {
  const lan = lanIp();
  const base = PUBLIC_URL || `http://${lan || 'localhost'}:${PORT}`;
  console.log('\n🎵 Song Queue พร้อมใช้งาน\n');
  console.log(`  หน้าเครื่องเล่น (เจ้าของ): http://localhost:${PORT}/player?key=${ADMIN_KEY}`);
  console.log(`  หน้าขอเพลง (แขก):         ${base}/`);
  console.log(`  รหัสเจ้าของ: ${ADMIN_KEY}`);
  console.log(`  ค้นหาด้วยชื่อเพลง: ${YT_API_KEY ? 'เปิด' : 'ปิด (ยังไม่ได้ตั้ง YT_API_KEY, วางลิงก์ได้อย่างเดียว)'}\n`);
});
