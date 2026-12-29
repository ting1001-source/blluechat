// BlueChat: a small chat app. Run with: node server.js
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
// Only link previews need these three. If a host lacks one, previews are switched off instead of the whole app failing to start
const optional = (name) => { try { return require(name); } catch { return null; } };
const https = optional('https');
const dns = optional('dns');
const net = optional('net');

// Online hosts set PORT; at home the server stays private to this computer
const PORT = process.env.PORT || 3001;
const HOST = process.env.PORT ? '0.0.0.0' : '127.0.0.1';
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || '123';
// Where chats are stored. On an online host this MUST be a persistent disk, or everything
// is wiped whenever the host restarts or redeploys. Set the DATA_DIR environment variable
// to the disk's mount path (e.g. /data), or mount a disk at /data.
const DATA_DIR = process.env.DATA_DIR
  || (process.platform !== 'win32' && fs.existsSync('/data') ? '/data' : __dirname);
fs.mkdirSync(DATA_DIR, { recursive: true });
if (process.env.PORT && DATA_DIR === __dirname)
  console.warn('WARNING: no persistent disk found. Chats, accounts and uploads will be LOST when this host restarts. Attach a disk and set DATA_DIR (or mount it at /data).');
const DATA_FILE = path.join(DATA_DIR, 'chatdata.js');
const UPLOAD_DIR = path.join(DATA_DIR, 'uploads');
const MAX_FILE = 5 * 1024 * 1024;        // 5 MB per file
const MAX_STORAGE = 500 * 1024 * 1024;   // 500 MB of files in total
const MAX_MEMBERS = 20;
const MAX_COMMUNITY = 100; // people in one community (and in each of its groups)
const MAX_COMMUNITY_GROUPS = 30;
const IMAGES = { png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg', gif: 'image/gif', webp: 'image/webp' };

// ---------- Saving ----------
const BACKUP_FILE = DATA_FILE + '.bak';
function loadData() {
  for (const file of [DATA_FILE, BACKUP_FILE]) {
    if (!fs.existsSync(file)) continue;
    try { return require(file); }
    catch (error) { console.error('Could not read ' + file + ': ' + error.message); }
  }
  if (fs.existsSync(DATA_FILE) || fs.existsSync(BACKUP_FILE)) {
    // Data exists but is unreadable: stop instead of starting empty and overwriting it
    console.error('Refusing to start with an empty database over unreadable data. Fix or restore the file.');
    process.exit(1);
  }
  return { users: {}, messages: [] };
}
const db = loadData();
db.groups ||= [];
db.statuses ||= []; // 24 hour statuses: { id, user, text, bg, file?, groups, time, expires, views }
db.communities ||= []; // folders of groups: { id, name, owner, members, general, emoji, color, created }
db.files ||= {};
db.sessions ||= {}; // sha256(token) -> { user, time }, kept so restarts do not log everyone out
db.push ||= {};
db.timers ||= {}; // chat key -> seconds after which its messages disappear
db.push.subs ||= {}; // username -> [{ endpoint, p256dh, auth }]: phones and browsers to notify

function save() {
  const temp = DATA_FILE + '.tmp';
  const text = 'module.exports = ' + JSON.stringify(db, null, 2) + ';\n';
  const fd = fs.openSync(temp, 'w');
  try { fs.writeSync(fd, text); fs.fsyncSync(fd); } finally { fs.closeSync(fd); }
  if (fs.existsSync(DATA_FILE)) fs.copyFileSync(DATA_FILE, BACKUP_FILE);
  fs.renameSync(temp, DATA_FILE);
}

// ---------- Helpers ----------
const SESSION_DAYS = 30;
const tokenKey = (token) => crypto.createHash('sha256').update(String(token)).digest('hex');
const sessions = {
  set(token, user) { db.sessions[tokenKey(token)] = { user, time: Date.now() }; save(); },
  get(token) {
    const entry = Object.hasOwn(db.sessions, tokenKey(token)) && db.sessions[tokenKey(token)];
    if (!entry || Date.now() - entry.time > SESSION_DAYS * 864e5) return undefined;
    return Object.hasOwn(db.users, entry.user) ? entry.user : undefined;
  },
  delete(token) { if (delete db.sessions[tokenKey(token)]) save(); },
  deleteUser(user) {
    for (const [key, e] of Object.entries(db.sessions)) if (e.user === user) delete db.sessions[key];
  },
};

// Problems we explain to the user; anything else becomes a generic message
class Problem extends Error {}
function fail(message) { throw new Problem(message); }

const hash = (password, salt) => crypto.scryptSync(password, salt, 32).toString('hex');

const findUser = (name) =>
  Object.hasOwn(db.users, String(name)) ? db.users[name] : fail('User not found');

// Money is stored in cents to avoid rounding errors
function login(username) {
  const token = crypto.randomBytes(24).toString('hex');
  sessions.set(token, username);
  return { token };
}

function currentUser(body) {
  const name = sessions.get(body.token) || fail('Please log in again');
  if (db.users[name].banned) fail('This account is banned');
  return name;
}

// 5 wrong guesses lock the admin panel for a minute
let adminFails = [];
const checkAdmin = (body) => {
  const now = Date.now();
  adminFails = adminFails.filter((t) => now - t < 60000);
  if (adminFails.length >= 5) fail('Too many wrong guesses. Wait a minute');
  const typed = Buffer.from(String(body.adminPassword));
  const real = Buffer.from(ADMIN_PASSWORD);
  if (typed.length !== real.length || !crypto.timingSafeEqual(typed, real)) {
    adminFails.push(now);
    fail('Wrong admin password');
  }
};

// Usernames ignore capitals and stray spaces: "Bob " finds "bob"
function cleanNames(body) {
  if (!body || typeof body !== 'object' || Array.isArray(body)) fail('Bad request');
  for (const field of ['to', 'with', 'username']) {
    if (typeof body[field] !== 'string') continue;
    const typed = body[field].trim();
    const real = Object.keys(db.users).find((u) => u.toLowerCase() === typed.toLowerCase());
    body[field] = real || typed;
  }
  return body;
}

const realName = (typed) =>
  Object.keys(db.users).find((u) => u.toLowerCase() === typed.toLowerCase()) || fail('User not found: ' + typed);

const capOf = (group) => (group.community ? MAX_COMMUNITY : MAX_MEMBERS);
function myCommunity(body, name) {
  const c = db.communities.find((x) => x.id === body.community);
  if (!c || !c.members.includes(name)) fail('Community not found');
  return c;
}
const communityOwner = (c) => (c.owner && c.members.includes(c.owner) ? c.owner : c.members[0]);
const groupsIn = (c) => db.groups.filter((g) => g.community === c.id);
// Takes someone out of a group; an empty group is deleted with its messages
function removeFromGroup(group, who, notice) {
  group.members = group.members.filter((m) => m !== who);
  if (!group.members.length) {
    for (const m of db.messages.filter((m) => m.group === group.id)) dropMessage(m);
    db.groups.splice(db.groups.indexOf(group), 1);
    delete db.timers['g:' + group.id];
    return;
  }
  if (notice) say({ group: group.id }, who, notice);
}
// A community's picture and colour, checked the same way as a group's
function lookOf(body) {
  const emoji = clean(body.emoji, 16);
  if (emoji && (letters(emoji) > 2 || /[A-Za-z0-9]/.test(emoji))) fail('Pick one emoji for the picture');
  const color = body.color === null || body.color === '' || body.color === undefined ? null : hueOf(Number(body.color));
  if (body.color !== null && body.color !== '' && body.color !== undefined && color === null) fail('Bad colour');
  return { emoji, color };
}

function myGroup(body, name) {
  const group = db.groups.find((g) => g.id === body.group);
  if (!group || !group.members.includes(name)) fail('Group not found');
  return group;
}

const imageType = (name) => IMAGES[path.extname(name).slice(1).toLowerCase()];

const AUDIO = { webm: 'audio/webm', ogg: 'audio/ogg', oga: 'audio/ogg', opus: 'audio/ogg', m4a: 'audio/mp4', mp4: 'audio/mp4', mp3: 'audio/mpeg', wav: 'audio/wav', aac: 'audio/aac' };
const audioType = (name) => AUDIO[path.extname(name).slice(1).toLowerCase()];

function fileInfo(id) {
  const f = db.files[id];
  return f && { id, name: f.name, size: f.size, image: !!imageType(f.name), audio: !!audioType(f.name) };
}

// Short plain-text description of a message (chat list, notifications, reply quotes)
const describe = (m) => m.text || (m.gif ? '🖼 GIF' : m.voice ? '🎤 Voice message' : m.poll ? '📊 ' + m.poll.question : m.file ? '📎 ' + (db.files[m.file]?.name || 'File') : '');

function removeFile(id) {
  try { fs.unlinkSync(path.join(UPLOAD_DIR, id)); } catch { /* already gone */ }
  delete db.files[id];
}

function dropMessage(message) {
  db.messages.splice(db.messages.indexOf(message), 1);
  previewImages.delete(message.id);
  if (message.file && db.files[message.file]) removeFile(message.file);
}

function dropStatus(st) {
  const at = db.statuses.indexOf(st);
  if (at >= 0) db.statuses.splice(at, 1);
  if (st.file && db.files[st.file]) removeFile(st.file);
}

// Files that were uploaded but never sent are deleted after an hour
function cleanUploads() {
  let changed = false;
  for (const [id, f] of Object.entries(db.files))
    if (!f.used && Date.now() - Date.parse(f.time) > 3600e3) { removeFile(id); changed = true; }
  if (changed) save();
}
function cleanSessions() {
  const old = Object.keys(db.sessions).filter((k) => Date.now() - db.sessions[k].time > SESSION_DAYS * 864e5);
  for (const k of old) delete db.sessions[k];
  if (old.length) save();
}
cleanUploads();
cleanSessions();
setInterval(() => { cleanUploads(); cleanSessions(); }, 3600e3).unref?.();

// ---------- Push notifications (shown even when BlueChat is closed) ----------
// Uses the Web Push standard with no extra packages. Everything is stored inside the
// existing chatdata.js, so no new storage is needed. If anything here is unsupported on the
// host, push is switched off and the rest of BlueChat keeps working.
const VAPID_SUBJECT = process.env.VAPID_SUBJECT || 'mailto:bluechat@example.com';
const PUSH_HOSTS = /(^|\.)(googleapis\.com|push\.services\.mozilla\.com|push\.apple\.com|notify\.windows\.com)$/;
const b64u = (buffer) => Buffer.from(buffer).toString('base64url');
let vapid = null;

function startPush() {
  try {
    require('https');
    if (!db.push.vapid) {
      const { publicKey, privateKey } = crypto.generateKeyPairSync('ec', { namedCurve: 'prime256v1' });
      const jwk = publicKey.export({ format: 'jwk' });
      db.push.vapid = {
        publicKey: b64u(Buffer.concat([Buffer.from([4]), Buffer.from(jwk.x, 'base64url'), Buffer.from(jwk.y, 'base64url')])),
        privateKey: privateKey.export({ type: 'pkcs8', format: 'pem' }),
      };
      save();
    }
    vapid = { publicKey: db.push.vapid.publicKey, key: crypto.createPrivateKey(db.push.vapid.privateKey) };
    // Make sure encryption works here before offering push to anyone
    const probe = crypto.createECDH('prime256v1');
    probe.generateKeys();
    encryptPush({ p256dh: b64u(probe.getPublicKey()), auth: b64u(crypto.randomBytes(16)) }, 'test');
  } catch (error) {
    vapid = null;
    console.error('Push notifications are unavailable on this host: ' + error.message);
  }
}

// Only real push services are allowed, so nobody can make the server call other addresses
function pushAllowed(endpoint) {
  let url;
  try { url = new URL(endpoint); } catch { return false; }
  if (endpoint.length > 600) return false;
  if (process.env.ALLOW_LOCAL_PUSH === '1' && url.protocol === 'http:' && url.hostname === '127.0.0.1') return true;
  return url.protocol === 'https:' && !url.username && !url.password && PUSH_HOSTS.test(url.hostname);
}

function hkdf(salt, key, info, length) {
  return Buffer.from(crypto.hkdfSync('sha256', key, salt, info, length));
}

// RFC 8291 (aes128gcm) message encryption
function encryptPush(sub, text) {
  const receiver = Buffer.from(sub.p256dh, 'base64url');
  const auth = Buffer.from(sub.auth, 'base64url');
  const ecdh = crypto.createECDH('prime256v1');
  ecdh.generateKeys();
  const sender = ecdh.getPublicKey();
  const shared = ecdh.computeSecret(receiver);
  const key = hkdf(auth, shared, Buffer.concat([Buffer.from('WebPush: info\0'), receiver, sender]), 32);
  const salt = crypto.randomBytes(16);
  const cek = hkdf(salt, key, Buffer.from('Content-Encoding: aes128gcm\0'), 16);
  const nonce = hkdf(salt, key, Buffer.from('Content-Encoding: nonce\0'), 12);
  const cipher = crypto.createCipheriv('aes-128-gcm', cek, nonce);
  const sealed = Buffer.concat([cipher.update(Buffer.concat([Buffer.from(text), Buffer.from([2])])), cipher.final(), cipher.getAuthTag()]);
  const header = Buffer.alloc(21);
  salt.copy(header, 0);
  header.writeUInt32BE(4096, 16);
  header[20] = sender.length;
  return Buffer.concat([header, sender, sealed]);
}

// RFC 8292 (VAPID) proof that the message comes from this server
function vapidHeader(endpoint) {
  const head = b64u(JSON.stringify({ typ: 'JWT', alg: 'ES256' }));
  const claims = b64u(JSON.stringify({
    aud: new URL(endpoint).origin,
    exp: Math.floor(Date.now() / 1000) + 12 * 3600,
    sub: VAPID_SUBJECT,
  }));
  const signature = crypto.sign('sha256', Buffer.from(head + '.' + claims), { key: vapid.key, dsaEncoding: 'ieee-p1363' });
  return `vapid t=${head}.${claims}.${b64u(signature)}, k=${vapid.publicKey}`;
}

const ownSubs = (user) => (Object.hasOwn(db.push.subs, user) ? db.push.subs[user] : []);

function removeSub(endpoint) {
  for (const [user, list] of Object.entries(db.push.subs)) {
    const kept = list.filter((s) => s.endpoint !== endpoint);
    if (kept.length) db.push.subs[user] = kept; else delete db.push.subs[user];
  }
}

function sendPush(sub, payload) {
  try {
    const url = new URL(sub.endpoint);
    const body = encryptPush(sub, JSON.stringify(payload));
    const request = (url.protocol === 'http:' ? require('http') : require('https')).request(url, {
      method: 'POST',
      timeout: 10000,
      headers: {
        'Content-Encoding': 'aes128gcm',
        'Content-Type': 'application/octet-stream',
        'Content-Length': body.length,
        TTL: '86400',
        Urgency: 'high',
        Authorization: vapidHeader(sub.endpoint),
      },
    }, (res) => {
      res.resume();
      if (res.statusCode === 404 || res.statusCode === 410) { removeSub(sub.endpoint); save(); } // device unsubscribed
      else if (res.statusCode >= 400) console.error('Push service refused a notification: ' + res.statusCode);
    });
    request.on('timeout', () => request.destroy());
    request.on('error', () => {});
    request.end(body);
  } catch (error) {
    console.error('Could not send a notification: ' + error.message);
  }
}

const chatKey = (m, user) => (m.group ? 'g:' + m.group : 'u:' + (m.from === user ? m.to : m.from));

function pushMessage(message) {
  if (!vapid) return;
  try {
    const group = message.group && db.groups.find((g) => g.id === message.group);
    const people = group ? group.members.filter((m) => m !== message.from) : [message.to];
    const text = describe(message);
    for (const user of people) {
      const subs = ownSubs(user);
      const account = Object.hasOwn(db.users, user) && db.users[user];
      if (!subs.length || !account || account.banned) continue;
      const key = chatKey(message, user);
      const mentioned = (message.mentions || []).includes(user);
      if ((account.muted || []).includes(key) && !mentioned) continue; // a mention gets through a muted chat
      const payload = {
        title: mentioned ? `${message.from} mentioned you${group ? ' in ' + group.name : ''}` : group ? `${message.from} in ${group.name}` : message.from,
        body: text.slice(0, 120),
        tag: key,
        open: group ? { group: group.id } : { with: message.from },
      };
      for (const sub of subs) sendPush(sub, payload);
    }
  } catch (error) {
    console.error('Could not prepare notifications: ' + error.message);
  }
}
startPush();

// ---------- Profiles ----------
// Stored on the user record as db.users[name].profile (no new files or folders)
// Counts visible characters; falls back to code points where Intl.Segmenter is missing
const letters = (t) => typeof Intl !== 'undefined' && Intl.Segmenter ? [...new Intl.Segmenter().segment(t)].length : Math.ceil([...t].length / 3);
const hueOf = (v) => (Number.isInteger(v) && v >= 0 && v < 360 ? v : null);
const clean = (v, max) => String(v ?? '').replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, max);
function publicProfile(name) {
  const p = (Object.hasOwn(db.users, name) && db.users[name].profile) || {};
  return { emoji: p.emoji || '', color: hueOf(p.color), banner: hueOf(p.banner), status: p.status || '', bio: p.bio || '', pronouns: p.pronouns || '' };
}
// Small version (no bio) that rides along with chats so avatars can be drawn
const looks = (names) => {
  const out = {};
  for (const n of new Set(names)) {
    const p = publicProfile(n);
    // Everyone is listed (plain people as {}) so a cleared profile also clears in other people's pages
    out[n] = p.emoji || p.color !== null || p.status ? { emoji: p.emoji, color: p.color, status: p.status } : {};
  }
  return out;
};

// ---------- Statuses (gone after 24 hours) ----------
const STATUS_MS = Number(process.env.STATUS_TTL_MS) || 24 * 3600e3; // (the setting is only for testing)
const STATUS_LOOKS = 8; // colour choices for a text status
// Who can see someone's statuses: people you have chatted with both ways, and (only if the status says so)
// people you share a group with
function contactsOf(user) {
  const sent = new Set(), got = new Set(), shared = new Set();
  for (const m of db.messages) {
    if (m.group || m.system) continue;
    if (m.from === user) sent.add(m.to); else if (m.to === user) got.add(m.from);
  }
  for (const g of db.groups) if (g.members.includes(user)) for (const x of g.members) shared.add(x);
  const chat = new Set([...sent].filter((x) => got.has(x)));
  shared.delete(user);
  return { chat, shared };
}
function statusVisible(st, viewer, contacts) {
  if (db.users[st.user]?.banned && st.user !== viewer) return false;
  return st.user === viewer || contacts.chat.has(st.user) || (st.groups && contacts.shared.has(st.user));
}
// One line per person with statuses: who, how many, how many you have not seen, newest time
function statusSummary(viewer) {
  if (!db.statuses.length) return [];
  const contacts = contactsOf(viewer);
  const now = Date.now();
  const by = new Map();
  for (const st of db.statuses) {
    if (st.expires <= now || !statusVisible(st, viewer, contacts)) continue;
    const e = by.get(st.user) || { user: st.user, count: 0, unseen: 0, latest: '' };
    e.count++;
    if (st.user !== viewer && !st.views[viewer]) e.unseen++;
    if (st.time > e.latest) e.latest = st.time;
    by.set(st.user, e);
  }
  return [...by.values()].sort((a, b) => (a.user === viewer ? -1 : b.user === viewer ? 1 : (b.unseen > 0) - (a.unseen > 0) || b.latest.localeCompare(a.latest)));
}

// ---------- Voice calls (one to one) ----------
// A call only exists in memory. The sound travels straight between the two devices (WebRTC);
// this server just passes the setup messages along and writes a line in the chat afterwards.
const calls = new Map(); // id -> call
const RING_MS = Number(process.env.CALL_RING_MS) || 45000;   // how long a call rings
const STALE_MS = Number(process.env.CALL_STALE_MS) || 15000; // a side that stopped checking in for this long has gone
function iceServers() {
  // Free public STUN servers work for most home and phone networks. Strict networks need a TURN
  // server: set TURN_URL (comma separated), TURN_USERNAME and TURN_PASSWORD on the host.
  const list = [{ urls: ['stun:stun.l.google.com:19302', 'stun:stun1.l.google.com:19302'] }];
  const urls = String(process.env.TURN_URL || '').split(',').map((u) => u.trim()).filter((u) => /^turns?:/i.test(u));
  if (urls.length) list.push({ urls, username: String(process.env.TURN_USERNAME || ''), credential: String(process.env.TURN_PASSWORD || '') });
  return list;
}
const liveCall = (user) => [...calls.values()].find((c) => c.state !== 'ended' && (c.caller === user || c.callee === user));
const clock = (secs) => `${Math.floor(secs / 60)}:${String(secs % 60).padStart(2, '0')}`;
function endCall(c, result) {
  if (c.state === 'ended') return;
  const connected = c.state === 'active' && c.answered;
  const secs = connected ? Math.max(0, Math.round((Date.now() - c.answered) / 1000)) : 0;
  c.state = 'ended';
  c.result = result;
  c.ended = Date.now();
  const line = result === 'ended' && connected ? `📞 Voice call · ${clock(secs)}`
    : result === 'declined' ? '📞 Call declined'
    : result === 'failed' ? '📞 Call could not connect'
    : '📞 Missed voice call';
  try { say({ with: c.callee }, c.caller, line); } catch (error) { console.error('Could not log a call: ' + error.message); }
  if (result === 'missed' && vapid) {
    for (const sub of ownSubs(c.callee)) sendPush(sub, { title: c.caller, body: '📞 Missed voice call', tag: 'call:' + c.id, open: { with: c.caller } });
  }
}
function sweepCalls() {
  const now = Date.now();
  for (const c of calls.values()) {
    if (c.state === 'ringing' && now - c.created > RING_MS) endCall(c, 'missed');
    else if (c.state === 'active' && [c.caller, c.callee].some((u) => now - (c.seen[u] || 0) > STALE_MS)) endCall(c, 'ended');
    else if (c.state === 'ended' && now - c.ended > 60000) calls.delete(c.id);
  }
}
setInterval(sweepCalls, 5000).unref?.();
function myCall(body, me) {
  const c = calls.get(String(body.call));
  if (!c || (c.caller !== me && c.callee !== me)) fail('Call not found');
  return c;
}

// ---------- GIFs (from KLIPY) ----------
// The key lives in the KLIPY_API_KEY setting of the host, never in this file or in the page.
const klipyKey = () => String(process.env.KLIPY_API_KEY || '').trim();
const KLIPY_BASE = (process.env.KLIPY_BASE || 'https://api.klipy.com/api/v1').replace(/\/+$/, '');
const gifCache = new Map(); // "query|page" -> { time, data }: repeat searches cost no extra call
const gifSeen = new Set(); // GIF addresses the library handed out, so only those can be sent
const gifUse = new Map(); // user -> times of recent library calls
const urlOf = (x) => (typeof x === 'string' ? x : x && typeof x.url === 'string' ? x.url : '');
function gifFile(item, format, sizes) {
  const files = item.file || item.files || {};
  const candidates = [...sizes.map((size) => files[size]?.[format]), files[format]];
  for (const c of candidates) {
    const url = urlOf(c);
    if (url && url.length <= 500 && /^https:\/\//i.test(url)) return { url, w: Math.min(4000, Math.max(0, Math.round(Number(c.width) || 0))), h: Math.min(4000, Math.max(0, Math.round(Number(c.height) || 0))) };
  }
  return null;
}
function gifFrom(item) {
  if (!item || typeof item !== 'object') return null;
  const full = gifFile(item, 'gif', ['md', 'sm', 'hd', 'xs']);
  if (!full) return null;
  const small = gifFile(item, 'gif', ['xs', 'sm', 'md']) || full;
  gifSeen.add(full.url);
  if (gifSeen.size > 20000) gifSeen.delete(gifSeen.values().next().value);
  return { url: full.url, w: full.w, h: full.h, preview: small.url, title: clean(item.title || item.slug || '', 80) };
}
function checkGif(g) {
  if (!g || typeof g !== 'object' || typeof g.url !== 'string') fail('Pick a GIF from the library');
  let u;
  try { u = new URL(g.url); } catch { fail('Pick a GIF from the library'); }
  const host = u.hostname.toLowerCase();
  // Only addresses the library gave out (or that live on klipy.com) can be sent as GIFs
  const known = gifSeen.has(g.url) || host === 'klipy.com' || host.endsWith('.klipy.com');
  if (u.protocol !== 'https:' || g.url.length > 500 || u.username || u.password || !known) fail('Pick a GIF from the library');
  const dim = (v) => Math.min(4000, Math.max(0, Math.round(Number(v) || 0)));
  return { url: g.url, w: dim(g.w), h: dim(g.h), title: clean(g.title, 80) };
}
async function klipyList(user, body) {
  if (!klipyKey()) fail('GIFs are not set up on this server yet');
  const q = clean(body.q, 60);
  const page = Math.min(20, Math.max(1, Math.round(Number(body.page)) || 1));
  const cacheKey = q.toLowerCase() + '|' + page;
  const hit = gifCache.get(cacheKey);
  if (hit && Date.now() - hit.time < (q ? 5 : 15) * 60000) return hit.data;
  // Each person can ask the library up to 30 times a minute
  const now = Date.now();
  const used = (gifUse.get(user) || []).filter((t) => now - t < 60000);
  if (used.length >= 30) fail('Slow down a little and try again in a moment');
  used.push(now);
  gifUse.set(user, used);
  const params = new URLSearchParams({ per_page: '24', page: String(page), rating: 'pg-13', customer_id: crypto.createHash('sha256').update(user).digest('hex').slice(0, 16) });
  if (q) params.set('q', q);
  let reply;
  try {
    reply = await fetchLimited(`${KLIPY_BASE}/${encodeURIComponent(klipyKey())}/gifs/${q ? 'search' : 'trending'}?${params}`, { max: 900000, accept: 'application/json' });
    if (reply.cut) throw new Error('too big');
  } catch (error) {
    console.error('GIF library error:', String(error.message || error).replace(klipyKey(), '***'));
    fail('The GIF library is not answering. Try again in a moment');
  }
  let json;
  try { json = JSON.parse(reply.body.toString('utf8')); } catch { fail('The GIF library sent something unreadable'); }
  const list = [json?.data?.data, json?.data, json?.results, json?.data?.results].find(Array.isArray) || [];
  const data = { gifs: list.map(gifFrom).filter(Boolean), more: !!(json?.data?.has_next ?? json?.has_next) };
  gifCache.set(cacheKey, { time: Date.now(), data });
  if (gifCache.size > 300) gifCache.delete(gifCache.keys().next().value);
  return data;
}

// ---------- Link previews ----------
// The server fetches the page (never the browser), only from public internet addresses:
// private, loopback and link-local addresses are refused, on every redirect too.
const ALLOW_LOCAL_PREVIEW = process.env.ALLOW_LOCAL_PREVIEW === '1'; // for automated tests only
const previewImages = new Map(); // message id -> { type, body }, kept in memory only
function privateIp(ip) {
  if (net.isIPv4(ip)) {
    const [a, b] = ip.split('.').map(Number);
    return a === 0 || a === 10 || a === 127 || a >= 224 || (a === 100 && b >= 64 && b <= 127) || (a === 169 && b === 254)
      || (a === 172 && b >= 16 && b <= 31) || (a === 192 && b === 168) || (a === 192 && b === 0) || (a === 198 && (b === 18 || b === 19));
  }
  const x = String(ip).toLowerCase();
  return x === '::' || x === '::1' || x.startsWith('::ffff:') || /^f[cdef]/.test(x) || /^fe[89ab]/.test(x) || x.startsWith('2001:db8') || x.startsWith('64:ff9b');
}
function safeLookup(host, options, cb) {
  if (typeof options === 'function') { cb = options; options = {}; }
  dns.lookup(host, { all: true }, (error, list) => {
    if (error) return cb(error);
    const ok = ALLOW_LOCAL_PREVIEW ? list : list.filter((a) => !privateIp(a.address));
    if (!ok.length) return cb(new Error('Blocked address'));
    if (options && options.all) return cb(null, ok);
    cb(null, ok[0].address, ok[0].family);
  });
}
function fetchLimited(address, { max, accept, hops = 3 }) {
  return new Promise((resolve, reject) => {
    let u;
    try { u = new URL(address); } catch { return reject(new Error('bad address')); }
    if (!['http:', 'https:'].includes(u.protocol) || u.username || u.password) return reject(new Error('bad address'));
    const port = u.port || (u.protocol === 'https:' ? '443' : '80');
    if (!ALLOW_LOCAL_PREVIEW && port !== '80' && port !== '443') return reject(new Error('blocked port'));
    const host = u.hostname.replace(/^\[|\]$/g, '');
    if (net.isIP(host) && !ALLOW_LOCAL_PREVIEW && privateIp(host)) return reject(new Error('blocked address'));
    const request = (u.protocol === 'https:' ? https : http).request({
      protocol: u.protocol, hostname: host, port, path: u.pathname + u.search, method: 'GET', lookup: safeLookup, timeout: 5000,
      headers: { 'User-Agent': 'Mozilla/5.0 (compatible; BlueChatPreview/1.0)', Accept: accept, 'Accept-Language': 'en' },
    }, (res) => {
      if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location) {
        res.resume();
        clearTimeout(hard);
        if (hops <= 0) return reject(new Error('too many redirects'));
        let next;
        try { next = new URL(res.headers.location, u).href; } catch { return reject(new Error('bad redirect')); }
        return fetchLimited(next, { max, accept, hops: hops - 1 }).then(resolve, reject);
      }
      if (res.statusCode !== 200) { res.resume(); clearTimeout(hard); return reject(new Error('status ' + res.statusCode)); }
      const type = String(res.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
      const chunks = [];
      let size = 0, done = false;
      const finish = (cut) => { if (done) return; done = true; clearTimeout(hard); resolve({ type, body: Buffer.concat(chunks).subarray(0, max), cut, url: u.href }); };
      res.on('data', (c) => { size += c.length; chunks.push(c); if (size >= max) { finish(true); res.destroy(); } });
      res.on('end', () => finish(false));
      res.on('error', (e) => { if (!done) { done = true; clearTimeout(hard); reject(e); } });
    });
    const hard = setTimeout(() => request.destroy(new Error('too slow')), 8000); // overall limit
    request.on('timeout', () => request.destroy(new Error('timeout')));
    request.on('error', (e) => { clearTimeout(hard); reject(e); });
    request.end();
  });
}
const ENTITIES = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", nbsp: ' ' };
const unescapeHtml = (t) => t.replace(/&(#x[0-9a-f]+|#\d+|[a-z]+);/gi, (m, e) => {
  if (e[0] === '#') { const n = e[1].toLowerCase() === 'x' ? parseInt(e.slice(2), 16) : parseInt(e.slice(1), 10); return n > 0 && n < 0x110000 ? String.fromCodePoint(n) : ''; }
  return Object.hasOwn(ENTITIES, e.toLowerCase()) ? ENTITIES[e.toLowerCase()] : m;
});
function parsePage(html, base) {
  const meta = {};
  for (const tag of html.matchAll(/<meta\s+([^>]*?)\/?>/gi)) {
    const attrs = {};
    for (const a of tag[1].matchAll(/([a-zA-Z:_-]+)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'>]+))/g)) attrs[a[1].toLowerCase()] = a[2] ?? a[3] ?? a[4] ?? '';
    const key = String(attrs.property || attrs.name || '').toLowerCase();
    if (key && attrs.content && !(key in meta)) meta[key] = attrs.content;
  }
  const pageTitle = /<title[^>]*>([\s\S]*?)<\/title>/i.exec(html)?.[1];
  const tidy = (t, max) => clean(unescapeHtml(String(t || '')), max);
  const title = tidy(meta['og:title'] || meta['twitter:title'] || pageTitle, 120);
  const description = tidy(meta['og:description'] || meta['twitter:description'] || meta.description, 220);
  if (!title && !description) return null;
  let image = null;
  try {
    const found = new URL(unescapeHtml(meta['og:image'] || meta['twitter:image'] || ''), base);
    if (['http:', 'https:'].includes(found.protocol)) image = found.href;
  } catch { /* no picture */ }
  return { title, description, site: tidy(meta['og:site_name'], 40) || new URL(base).hostname.replace(/^www\./, ''), image };
}
async function loadPreviewImage(id, address) {
  const pic = await fetchLimited(address, { max: 600000, accept: 'image/*' });
  if (pic.cut || !/^image\/(png|jpeg|gif|webp)$/.test(pic.type)) return null;
  if (previewImages.size >= 100) previewImages.delete(previewImages.keys().next().value);
  const entry = { type: pic.type, body: pic.body };
  previewImages.set(id, entry);
  return entry;
}
let previewing = 0;
async function attachPreview(message) {
  if (!https || !dns || !net) return; // not available on this host
  const found = /https?:\/\/[^\s<>"']+/i.exec(message.text || '');
  if (!found || previewing >= 4) return;
  const link = found[0].replace(/[.,!?;:)\]]+$/, '');
  previewing++;
  try {
    const page = await fetchLimited(link, { max: 300000, accept: 'text/html,application/xhtml+xml' });
    if (!/html/.test(page.type)) return;
    const info = parsePage(page.body.toString('utf8'), page.url);
    if (!info) return;
    let image = false;
    if (info.image) {
      try { image = !!(await loadPreviewImage(message.id, info.image)); } catch { /* the text preview is still useful */ }
    }
    if (!db.messages.includes(message)) { previewImages.delete(message.id); return; }
    // imageUrl stays on the server: it lets the picture be fetched again after a restart
    message.preview = { url: link, title: info.title, description: info.description, site: info.site, image, ...(image ? { imageUrl: info.image } : {}) };
    save();
  } catch { /* no preview for this link */ } finally { previewing--; }
}
function makePoll(p) {
  if (!p || typeof p !== 'object' || Array.isArray(p)) fail('Bad poll');
  const question = clean(p.question, 120);
  if (!question) fail('Ask a question');
  const seen = new Set(), options = [];
  for (const o of Array.isArray(p.options) ? p.options : []) {
    const text = clean(o, 60);
    if (text && !seen.has(text.toLowerCase())) { seen.add(text.toLowerCase()); options.push({ text, votes: [] }); }
  }
  if (options.length < 2) fail('A poll needs at least 2 different options');
  if (options.length > 6) fail('A poll can have up to 6 options');
  return { question, options, multi: !!p.multi, closed: false };
}

// ---------- Presence, typing and reactions ----------
// Who is online and who is typing only lives in memory (it is meaningless after a restart).
// The "last seen" time is also written to the user record, at most once every 5 minutes.
const presence = new Map();   // name -> time of last activity
const typing = new Map();     // chat key -> Map(name -> time)
const ONLINE_MS = 15000, TYPING_MS = 5000;
const REACTIONS = ['👍', '❤️', '😂', '😮', '😢', '🔥', '🎉', '👎'];
function touch(name) {
  const now = Date.now();
  presence.set(name, now);
  const u = db.users[name];
  if (!u.lastSeen || now - u.lastSeen > 300000) { u.lastSeen = now; save(); }
}
const isOnline = (name) => Date.now() - (presence.get(name) || 0) < ONLINE_MS;
const lastSeen = (name) => {
  const t = presence.get(name) || (Object.hasOwn(db.users, name) && db.users[name].lastSeen) || 0;
  return t ? new Date(t).toISOString() : null;
};
const talkKey = (me, body) => body.group ? 'g:' + body.group : 'd:' + [me, body.with].sort().join('|');
function whoIsTyping(key, me) {
  const room = typing.get(key);
  if (!room) return [];
  const now = Date.now();
  for (const [n, t] of room) if (now - t > TYPING_MS) room.delete(n);
  if (!room.size) typing.delete(key);
  return [...room.keys()].filter((n) => n !== me);
}
// A message the person is allowed to see (they are in the chat or the group)
function visibleMessage(id, name) {
  const m = db.messages.find((x) => x.id === id) || fail('Message not found');
  const ok = m.group ? db.groups.find((g) => g.id === m.group)?.members.includes(name) : m.from === name || m.to === name;
  if (!ok || m.system) fail('Message not found');
  return m;
}
const sameTalk = (a, b) => a.group ? a.group === b.group : !b.group && [a.from, a.to].sort().join() === [b.from, b.to].sort().join();

// ---------- Posting, notices, mentions, timers ----------
const TIMERS = { 3600: '1 hour', 86400: '1 day', 604800: '1 week' };
const keyOfMessage = (m) => (m.group ? 'g:' + m.group : 'd:' + [m.from, m.to].sort().join('|'));
const ownerOf = (g) => g.owner && g.members.includes(g.owner) ? g.owner : g.members[0];
function findMentions(text, from, people) {
  const out = new Set();
  for (const m of String(text).matchAll(/@([A-Za-z0-9_]{3,20})/g)) {
    const real = people.find((p) => p.toLowerCase() === m[1].toLowerCase());
    if (real && real !== from) out.add(real);
  }
  return [...out];
}
// Adds a message to the chat, keeps the latest 200 and saves
function post(message, quiet) {
  const seconds = db.timers[keyOfMessage(message)];
  if (seconds && !message.system) message.expires = Date.now() + seconds * 1000;
  db.messages.push(message);
  const talk = db.messages.filter((m) => sameTalk(m, message));
  // Pinned messages are never the ones that get trimmed
  const oldest = talk.find((m) => !m.pinned);
  if (talk.length > 200 && oldest) dropMessage(oldest);
  save();
  if (!quiet) {
    pushMessage(message);
    if (message.text) attachPreview(message).catch(() => {});
  }
}
// A grey notice in the chat, such as "amy renamed the group"
function say(body, from, text) {
  const message = { id: crypto.randomUUID(), from, text, time: new Date().toISOString(), system: true };
  if (body.group) {
    const g = db.groups.find((x) => x.id === body.group);
    if (!g) return;
    message.group = g.id;
    message.readBy = [...g.members];
  } else { message.to = body.with; message.read = true; }
  post(message, true);
}
function purgeExpired() {
  const now = Date.now();
  const gone = db.messages.filter((m) => m.expires && m.expires <= now && !m.pinned);
  const old = db.statuses.filter((st) => st.expires <= now);
  if (!gone.length && !old.length) return;
  for (const m of gone) dropMessage(m);
  for (const st of old) dropStatus(st);
  save();
}
setInterval(purgeExpired, 20000).unref?.();
purgeExpired();
function copyUpload(id, owner) {
  const f = (Object.hasOwn(db.files, id) && db.files[id]) || fail('The file is gone');
  if (Object.values(db.files).reduce((sum, x) => sum + x.size, 0) + f.size > MAX_STORAGE) fail('The server is out of file space');
  const copy = crypto.randomUUID();
  try { fs.copyFileSync(path.join(UPLOAD_DIR, id), path.join(UPLOAD_DIR, copy)); } catch { fail('The file is gone'); }
  db.files[copy] = { name: f.name, size: f.size, owner, used: true, time: new Date().toISOString() };
  return copy;
}

let signups = [];
const loginMisses = new Map(); // lower-case name -> times of recent wrong passwords

// ---------- Actions ----------
const actions = {
  register({ username, password }) {
    // Stops scripts from filling the database with accounts
    const now = Date.now();
    signups = signups.filter((t) => now - t < 60000);
    if (signups.length >= 20) fail('Too many new accounts right now. Try again in a minute');
    if (Object.keys(db.users).length >= 5000) fail('This server is full');
    if (typeof username !== 'string' || !/^[A-Za-z0-9_]{3,20}$/.test(username) || username === '__proto__' || username.toUpperCase() === 'ADMIN')
      fail('Username: 3-20 letters, numbers or _');
    if (typeof password !== 'string' || !password) fail('Password is required');
    if (Object.hasOwn(db.users, username)) fail('Username already taken');
    signups.push(now);
    const salt = crypto.randomBytes(16).toString('hex');
    db.users[username] = { salt, hash: hash(password, salt) };
    save();
    return login(username);
  },

  login({ username, password }) {
    const name = String(username);
    // 5 wrong passwords for one account pause logging in to it for a minute
    const now = Date.now();
    const misses = (loginMisses.get(name.toLowerCase()) || []).filter((t) => now - t < 60000);
    if (misses.length >= 5) fail('Too many wrong tries. Wait a minute');
    const user = Object.hasOwn(db.users, name) ? db.users[name] : null;
    if (!user || hash(String(password), user.salt) !== user.hash) {
      misses.push(now);
      loginMisses.set(name.toLowerCase().slice(0, 40), misses);
      if (loginMisses.size > 5000) loginMisses.delete(loginMisses.keys().next().value);
      fail('Wrong username or password');
    }
    loginMisses.delete(name.toLowerCase());
    if (user.banned) fail('This account is banned');
    return login(name);
  },

  logout({ token }) {
    sessions.delete(token);
    return {};
  },

  me(body) {
    const username = currentUser(body);
    touch(username);
    purgeExpired();
    const chats = new Map(); // chat key -> { name, group?, unread, last }
    for (const g of db.groups)
      if (g.members.includes(username)) chats.set('g:' + g.id, { name: g.name, group: g.id, created: g.created || '', unread: 0, last: null, emoji: g.emoji || '', color: hueOf(g.color), ...(g.community ? { community: g.community } : {}) });
    for (const m of db.messages) {
      let chat;
      if (m.group) {
        chat = chats.get('g:' + m.group);
        if (!chat) continue;
        if (!m.readBy.includes(username)) { chat.unread++; if (m.mentions?.includes(username)) chat.mention = true; }
      } else if (m.from === username || m.to === username) {
        const other = m.from === username ? m.to : m.from;
        if (!chats.has('u:' + other)) chats.set('u:' + other, { name: other, unread: 0, last: null, online: isOnline(other) });
        chat = chats.get('u:' + other);
        if (m.to === username && !m.read) { chat.unread++; if (m.mentions?.includes(username)) chat.mention = true; }
      } else continue;
      const text = describe(m);
      chat.last = { text: text.slice(0, 80), from: m.from, time: m.time, ...(m.system ? { system: true } : {}) };
    }
    // Newest conversation first
    const sorted = [...chats.values()].sort((a, b) =>
      (b.last?.time || b.created || '').localeCompare(a.last?.time || a.created || ''));
    const people = [username, ...sorted.flatMap((c) => c.group ? (db.groups.find((g) => g.id === c.group)?.members || []) : [c.name])];
    const communities = db.communities.filter((c) => c.members.includes(username)).map((c) => ({
      id: c.id, name: c.name, emoji: c.emoji || '', color: hueOf(c.color), owner: communityOwner(c), count: c.members.length,
      groups: groupsIn(c).map((g) => ({ id: g.id, name: g.name, emoji: g.emoji || '', color: hueOf(g.color), count: g.members.length, joined: g.members.includes(username), general: c.general === g.id })),
    }));
    const stat = statusSummary(username);
    sweepCalls();
    const ringing = [...calls.values()].find((c) => c.state === 'ringing' && c.callee === username);
    return { username, chats: sorted, communities, gifOn: !!klipyKey(), ...(ringing ? { call: { id: ringing.id, from: ringing.caller } } : {}), muted: db.users[username].muted || [], tags: db.users[username].tags || {}, statuses: stat, profiles: looks([...people, ...stat.map((x) => x.user)]), mine: publicProfile(username) };
  },

  // Works for a private chat ({ with: name }) and a group ({ group: id })
  send(body) {
    const from = currentUser(body);
    const text = String(body.text || '').trim();
    if (text.length > 500) fail('Messages can be up to 500 characters');
    const message = { id: crypto.randomUUID(), from, text, time: new Date().toISOString() };
    if (body.group) {
      message.group = myGroup(body, from).id;
      message.readBy = [from];
    } else {
      findUser(body.with);
      if (body.with === from) fail('You cannot message yourself');
      message.to = body.with;
      message.read = false;
    }
    if (body.poll !== undefined) {
      if (text || body.fileId) fail('A poll cannot also have text or a file');
      message.poll = makePoll(body.poll);
    }
    if (body.gif !== undefined) {
      if (text || body.fileId || body.poll !== undefined) fail('A GIF cannot also have text, a file or a poll');
      message.gif = checkGif(body.gif);
    }
    if (body.fileId) {
      const f = db.files[body.fileId];
      if (!f || f.owner !== from || f.used) fail('The upload expired. Attach the file again');
      if (body.voice !== undefined) {
        if (!audioType(f.name)) fail('Voice messages need an audio recording');
        const seconds = Number(body.voice);
        if (!(seconds >= 1 && seconds <= 600)) fail('Voice messages can be up to 10 minutes');
        message.voice = Math.round(seconds);
      }
      f.used = true;
      message.file = body.fileId;
    }
    if (!text && !message.file && !message.poll && !message.gif) fail('Type a message or attach a file');
    if (typeof body.replyTo === 'string') {
      const quoted = db.messages.find((x) => x.id === body.replyTo);
      // Quote a message from this same conversation only; if it is gone, send normally
      if (quoted && sameTalk(quoted, message))
        message.reply = { id: quoted.id, from: quoted.from, text: describe(quoted).slice(0, 100) };
    }
    typing.get(talkKey(from, body))?.delete(from);
    const mentions = findMentions(text, from, message.group ? db.groups.find((g) => g.id === message.group).members : [message.to]);
    if (mentions.length) message.mentions = mentions;
    post(message);
    return {};
  },

  chat(body) {
    const name = currentUser(body);
    touch(name);
    purgeExpired();
    let talk, reply;
    if (body.group) {
      const group = myGroup(body, name);
      talk = db.messages.filter((m) => m.group === group.id);
      if (!body.peek) for (const m of talk) if (!m.readBy.includes(name)) { m.readBy.push(name); m.changed = true; }
      reply = { name: group.name, ...(group.community ? { community: db.communities.find((c) => c.id === group.community)?.name || '' } : {}), members: group.members, owner: ownerOf(group), emoji: group.emoji || '', color: hueOf(group.color), timer: db.timers['g:' + group.id] || 0, typing: whoIsTyping(talkKey(name, body), name), online: group.members.filter(isOnline) };
    } else {
      const other = String(body.with);
      findUser(other);
      if (other === name) fail('You cannot message yourself');
      talk = db.messages.filter((m) => !m.group && ((m.from === name && m.to === other) || (m.from === other && m.to === name)));
      if (!body.peek) for (const m of talk) if (m.to === name && !m.read) { m.read = true; m.changed = true; }
      reply = { name: other, timer: db.timers[talkKey(name, { with: other })] || 0, typing: whoIsTyping(talkKey(name, { with: other }), name), online: isOnline(other), lastSeen: lastSeen(other) };
    }
    if (talk.some((m) => m.changed)) {
      for (const m of talk) delete m.changed;
      save();
    }
    const starred = new Set(db.users[name].stars || []);
    return { ...reply, profiles: looks([name, ...(reply.members || [reply.name])]), you: name, messages: talk.map((m) => {
      const out = { ...m, file: m.file && fileInfo(m.file) };
      if (starred.has(m.id)) out.starred = true;
      if (m.preview) { out.preview = { ...m.preview }; delete out.preview.imageUrl; }
      return out;
    }) };
  },

  createGroup(body) {
    const me = currentUser(body);
    const name = String(body.name || '').trim();
    if (!name || name.length > 30) fail('Group name must be 1 to 30 characters');
    const typed = String(body.members || '').split(/[,\s]+/).filter(Boolean);
    const members = [...new Set([me, ...typed.map(realName)])];
    let community = null;
    if (body.community) {
      // A group inside a community: made by its owner, for people who are already in the community
      community = myCommunity(body, me);
      if (communityOwner(community) !== me) fail('Only the person who made the community can add groups');
      if (groupsIn(community).length >= MAX_COMMUNITY_GROUPS) fail('A community can have up to ' + MAX_COMMUNITY_GROUPS + ' groups');
      const outsider = members.find((m) => !community.members.includes(m));
      if (outsider) fail(outsider + ' is not in this community. Add them to the community first');
    } else {
      if (members.length < 2) fail('Add at least one other person');
      if (members.length > MAX_MEMBERS) fail('Groups can have up to ' + MAX_MEMBERS + ' people');
      if (db.groups.filter((g) => !g.community && g.members.includes(me)).length >= 20) fail('You are in too many groups');
    }
    const group = { id: crypto.randomUUID(), name, owner: me, members, created: new Date().toISOString(), ...(community ? { community: community.id } : {}) };
    db.groups.push(group);
    save();
    return { id: group.id };
  },

  addMember(body) {
    const me = currentUser(body);
    const group = myGroup(body, me);
    findUser(body.username);
    if (group.members.includes(body.username)) fail(body.username + ' is already in this group');
    if (group.members.length >= capOf(group)) fail('Groups can have up to ' + capOf(group) + ' people');
    if (group.community && !db.communities.find((c) => c.id === group.community)?.members.includes(body.username))
      fail(body.username + ' is not in this community. Add them to the community first');
    group.members.push(body.username);
    // Old messages are history to the newcomer, not 200 unread ones
    for (const m of db.messages) if (m.group === group.id && !m.readBy.includes(body.username)) m.readBy.push(body.username);
    save();
    say({ group: group.id }, me, `${me} added ${body.username}`);
    return {};
  },

  editGroup(body) {
    const me = currentUser(body);
    const group = myGroup(body, me);
    const notes = [];
    if (body.name !== undefined) {
      const name = String(body.name).trim();
      if (!name || name.length > 30) fail('Group name must be 1 to 30 characters');
      if (name !== group.name) { group.name = name; notes.push(`${me} renamed the group to "${name}"`); }
    }
    if (body.emoji !== undefined || body.color !== undefined) {
      const emoji = clean(body.emoji, 16);
      if (emoji && (letters(emoji) > 2 || /[A-Za-z0-9]/.test(emoji))) fail('Pick one emoji for the group picture');
      const color = body.color === null || body.color === '' || body.color === undefined ? null : hueOf(Number(body.color));
      if (body.color !== null && body.color !== '' && body.color !== undefined && color === null) fail('Bad colour');
      if (emoji !== (group.emoji || '') || color !== hueOf(group.color)) {
        group.emoji = emoji; group.color = color;
        notes.push(`${me} changed the group picture`);
      }
    }
    save();
    for (const n of notes) say({ group: group.id }, me, n);
    return {};
  },

  removeMember(body) {
    const me = currentUser(body);
    const group = myGroup(body, me);
    if (ownerOf(group) !== me) fail('Only the person who made the group can remove people');
    const who = String(body.username);
    if (who === me) fail('Use Leave group to leave');
    if (!group.members.includes(who)) fail(who + ' is not in this group');
    group.members = group.members.filter((m) => m !== who);
    save();
    say({ group: group.id }, me, `${me} removed ${who}`);
    return {};
  },

  leaveGroup(body) {
    const me = currentUser(body);
    const group = myGroup(body, me);
    group.members = group.members.filter((m) => m !== me);
    if (!group.members.length) {
      for (const m of db.messages.filter((m) => m.group === group.id)) dropMessage(m);
      db.groups.splice(db.groups.indexOf(group), 1);
      delete db.timers['g:' + group.id];
      save();
    } else {
      save();
      say({ group: group.id }, me, `${me} left`);
    }
    return {};
  },


  // ---------- Communities: a folder of groups ----------
  createCommunity(body) {
    const me = currentUser(body);
    const name = String(body.name || '').trim();
    if (!name || name.length > 30) fail('Community name must be 1 to 30 characters');
    const { emoji, color } = lookOf(body);
    const typed = String(body.members || '').split(/[,\s]+/).filter(Boolean);
    const members = [...new Set([me, ...typed.map(realName)])];
    if (members.length > MAX_COMMUNITY) fail('Communities can have up to ' + MAX_COMMUNITY + ' people');
    if (db.communities.filter((c) => c.members.includes(me)).length >= 10) fail('You are in too many communities');
    const now = new Date().toISOString();
    const c = { id: crypto.randomUUID(), name, owner: me, members, emoji, color, created: now };
    // Everyone starts in General, so there is always one place to talk
    const general = { id: crypto.randomUUID(), name: 'General', owner: me, members: [...members], created: now, community: c.id };
    c.general = general.id;
    db.communities.push(c);
    db.groups.push(general);
    save();
    return { id: c.id, group: general.id };
  },

  community(body) {
    const me = currentUser(body);
    const c = myCommunity(body, me);
    const owner = communityOwner(c);
    return {
      id: c.id, name: c.name, emoji: c.emoji || '', color: hueOf(c.color), owner,
      members: c.members.map((n) => ({ name: n, online: isOnline(n) })),
      profiles: looks(c.members),
    };
  },

  editCommunity(body) {
    const me = currentUser(body);
    const c = myCommunity(body, me);
    if (communityOwner(c) !== me) fail('Only the person who made the community can change it');
    if (body.name !== undefined) {
      const name = String(body.name).trim();
      if (!name || name.length > 30) fail('Community name must be 1 to 30 characters');
      c.name = name;
    }
    if (body.emoji !== undefined || body.color !== undefined) {
      const { emoji, color } = lookOf(body);
      c.emoji = emoji; c.color = color;
    }
    save();
    return {};
  },

  addCommunityMember(body) {
    const me = currentUser(body);
    const c = myCommunity(body, me);
    if (communityOwner(c) !== me) fail('Only the person who made the community can add people');
    findUser(body.username);
    if (c.members.includes(body.username)) fail(body.username + ' is already in this community');
    if (c.members.length >= MAX_COMMUNITY) fail('Communities can have up to ' + MAX_COMMUNITY + ' people');
    c.members.push(body.username);
    const general = db.groups.find((g) => g.id === c.general);
    if (general && !general.members.includes(body.username) && general.members.length < MAX_COMMUNITY) {
      general.members.push(body.username);
      for (const m of db.messages) if (m.group === general.id && !m.readBy.includes(body.username)) m.readBy.push(body.username);
      save();
      say({ group: general.id }, me, `${me} added ${body.username} to the community`);
    } else save();
    return {};
  },

  removeCommunityMember(body) {
    const me = currentUser(body);
    const c = myCommunity(body, me);
    if (communityOwner(c) !== me) fail('Only the person who made the community can remove people');
    const who = String(body.username);
    if (who === me) fail('Use Leave community to leave');
    if (!c.members.includes(who)) fail(who + ' is not in this community');
    c.members = c.members.filter((m) => m !== who);
    for (const g of groupsIn(c)) if (g.members.includes(who)) removeFromGroup(g, who, `${me} removed ${who} from the community`);
    save();
    return {};
  },

  leaveCommunity(body) {
    const me = currentUser(body);
    const c = myCommunity(body, me);
    c.members = c.members.filter((m) => m !== me);
    for (const g of groupsIn(c)) if (g.members.includes(me)) removeFromGroup(g, me, `${me} left the community`);
    if (!c.members.length) db.communities.splice(db.communities.indexOf(c), 1);
    save();
    return {};
  },

  // Deleting a community keeps its groups and their messages: they become ordinary groups
  deleteCommunity(body) {
    const me = currentUser(body);
    const c = myCommunity(body, me);
    if (communityOwner(c) !== me) fail('Only the person who made the community can delete it');
    for (const g of groupsIn(c)) delete g.community;
    db.communities.splice(db.communities.indexOf(c), 1);
    save();
    return {};
  },

  // Anyone in a community can join any of its groups
  joinGroup(body) {
    const me = currentUser(body);
    const group = db.groups.find((g) => g.id === body.group);
    const c = group?.community && db.communities.find((x) => x.id === group.community);
    if (!group || !c || !c.members.includes(me)) fail('Group not found');
    if (group.members.includes(me)) fail('You are already in this group');
    if (group.members.length >= capOf(group)) fail('This group is full');
    group.members.push(me);
    for (const m of db.messages) if (m.group === group.id && !m.readBy.includes(me)) m.readBy.push(me);
    save();
    say({ group: group.id }, me, `${me} joined`);
    return { id: group.id };
  },

  // ---------- Tags (your own labels on chats; nobody else sees them) ----------
  setTags(body) {
    const me = currentUser(body);
    const account = db.users[me];
    const key = String(body.key);
    if (!/^(u:[A-Za-z0-9_]{3,20}|g:[0-9a-f-]{36})$/.test(key)) fail('Bad request');
    if (key.startsWith('g:') && !db.groups.find((g) => 'g:' + g.id === key)?.members.includes(me)) fail('Group not found');
    const wanted = Array.isArray(body.tags) ? body.tags : [];
    const tags = [];
    for (const raw of wanted) {
      const tag = String(raw).replace(/[\u0000-\u001f]/g, '').replace(/\s+/g, ' ').trim().slice(0, 16);
      if (tag && !tags.some((t) => t.toLowerCase() === tag.toLowerCase())) tags.push(tag);
    }
    if (tags.length > 5) fail('A chat can have up to 5 tags');
    const all = { ...(account.tags || {}) };
    if (tags.length) all[key] = tags; else delete all[key];
    // Reuse the spelling of a tag that already exists, and keep the number of different tags small
    const names = new Map();
    for (const list of Object.values(all)) for (const t of list) if (!names.has(t.toLowerCase())) names.set(t.toLowerCase(), t);
    if (names.size > 20) fail('You can have up to 20 different tags');
    if (Object.keys(all).length > 300) fail('Too many tagged chats');
    for (const k of Object.keys(all)) all[k] = all[k].map((t) => names.get(t.toLowerCase()));
    account.tags = all;
    save();
    return {};
  },

  // Rename a tag everywhere; an empty new name removes it everywhere
  renameTag(body) {
    const me = currentUser(body);
    const account = db.users[me];
    const from = String(body.from || '').toLowerCase();
    const to = String(body.to || '').replace(/[\u0000-\u001f]/g, '').replace(/\s+/g, ' ').trim().slice(0, 16);
    const all = account.tags || {};
    for (const key of Object.keys(all)) {
      const list = [];
      for (const t of all[key]) {
        const name = t.toLowerCase() === from ? to : t;
        if (name && !list.some((x) => x.toLowerCase() === name.toLowerCase())) list.push(name);
      }
      if (list.length) all[key] = list; else delete all[key];
    }
    account.tags = all;
    save();
    return {};
  },

  // ---------- Statuses ----------
  postStatus(body) {
    const me = currentUser(body);
    const text = String(body.text || '').replace(/\r/g, '').trim();
    if (text.length > 200) fail('A status can be up to 200 characters');
    const bg = Math.round(Number(body.bg)) || 0;
    if (bg < 0 || bg >= STATUS_LOOKS) fail('Bad colour');
    const st = { id: crypto.randomUUID(), user: me, text, bg, groups: !!body.groups, time: new Date().toISOString(), expires: Date.now() + STATUS_MS, views: {} };
    if (body.fileId) {
      const f = db.files[body.fileId];
      if (!f || f.owner !== me || f.used) fail('The upload expired. Attach the photo again');
      if (!imageType(f.name)) fail('A status can only use a picture');
      st.file = body.fileId;
    }
    if (!text && !st.file) fail('Write something or add a photo');
    if (db.statuses.filter((x) => x.user === me).length >= 10) fail('You can have up to 10 statuses at a time. Delete one first');
    if (st.file) db.files[st.file].used = true;
    db.statuses.push(st);
    save();
    return { id: st.id };
  },

  // A person's current statuses, oldest first. Your own come with the list of people who saw them
  statusList(body) {
    const me = currentUser(body);
    const who = realName(String(body.user || ''));
    const contacts = contactsOf(me);
    const now = Date.now();
    const items = db.statuses
      .filter((st) => st.user === who && st.expires > now && statusVisible(st, me, contacts))
      .sort((a, b) => a.time.localeCompare(b.time))
      .map((st) => ({
        id: st.id, text: st.text, bg: st.bg, time: st.time, seen: who === me || !!st.views[me],
        ...(st.file ? { file: fileInfo(st.file) } : {}),
        ...(who === me ? { groups: st.groups, views: Object.entries(st.views).sort((a, b) => b[1].localeCompare(a[1])).map(([name, time]) => ({ name, time })) } : {}),
      }));
    return { user: who, items, profiles: looks([who, ...items.flatMap((i) => (i.views || []).map((v) => v.name))]) };
  },

  viewStatus(body) {
    const me = currentUser(body);
    const st = db.statuses.find((x) => x.id === body.id && x.expires > Date.now());
    if (!st || !statusVisible(st, me, contactsOf(me))) fail('Status not found');
    if (st.user !== me && !st.views[me]) { st.views[me] = new Date().toISOString(); save(); }
    return {};
  },

  deleteStatus(body) {
    const me = currentUser(body);
    const st = db.statuses.find((x) => x.id === body.id);
    if (!st || st.user !== me) fail('Status not found');
    dropStatus(st);
    save();
    return {};
  },

  // ---------- Voice calls ----------
  callStart(body) {
    const me = currentUser(body);
    sweepCalls();
    const other = realName(String(body.with || ''));
    if (other === me) fail('You cannot call yourself');
    if (db.users[other].banned) fail(other + ' cannot take calls');
    if (liveCall(me)) fail('You are already in a call');
    if (liveCall(other)) fail(other + ' is on another call');
    const c = { id: crypto.randomUUID(), caller: me, callee: other, state: 'ringing', created: Date.now(), n: 0, seen: { [me]: Date.now() }, queues: { [me]: [], [other]: [] } };
    calls.set(c.id, c);
    touch(me);
    if (vapid) for (const sub of ownSubs(other)) sendPush(sub, { title: me, body: '📞 Incoming voice call', tag: 'call:' + c.id, open: { with: me } });
    return { id: c.id, ice: iceServers() };
  },

  callAccept(body) {
    const me = currentUser(body);
    const c = myCall(body, me);
    if (c.callee !== me) fail('Only the person being called can answer');
    if (c.state !== 'ringing') fail('This call is over');
    c.state = 'active';
    c.answered = Date.now();
    c.seen[me] = Date.now();
    return { ice: iceServers() };
  },

  // Both sides ask about every second: what state is the call in, and what did the other side send
  callSync(body) {
    const me = currentUser(body);
    sweepCalls();
    const c = myCall(body, me);
    c.seen[me] = Date.now();
    const after = Math.max(0, Math.round(Number(body.after)) || 0);
    return {
      state: c.state, result: c.result || '', peer: me === c.caller ? c.callee : c.caller,
      signals: c.queues[me].filter((x) => x.n > after),
    };
  },

  callSignal(body) {
    const me = currentUser(body);
    const c = myCall(body, me);
    if (c.state === 'ended') fail('This call is over');
    if (!['offer', 'answer', 'candidate'].includes(body.kind)) fail('Bad call message');
    const data = String(body.data ?? '');
    if (!data || data.length > 8000) fail('Bad call message');
    const peer = me === c.caller ? c.callee : c.caller;
    if (c.n >= 600) fail('Too many call messages');
    c.queues[peer].push({ n: ++c.n, kind: body.kind, data });
    c.seen[me] = Date.now();
    return {};
  },

  callEnd(body) {
    const me = currentUser(body);
    const c = myCall(body, me);
    if (c.state === 'ended') return {};
    const result = body.failed ? 'failed'
      : c.state === 'ringing' ? (me === c.caller ? 'missed' : 'declined')
      : 'ended';
    endCall(c, result);
    return {};
  },

  // Search the GIF library (an empty search shows what is trending)
  gifs(body) {
    return klipyList(currentUser(body), body);
  },

  // ---------- Notifications ----------
  pushInfo(body) {
    currentUser(body);
    return { enabled: !!vapid, key: vapid ? vapid.publicKey : null };
  },

  pushSubscribe(body) {
    const user = currentUser(body);
    if (!vapid) fail('Push notifications are not available on this server');
    const s = body.subscription || {};
    const sub = { endpoint: String(s.endpoint || ''), p256dh: String((s.keys || {}).p256dh || ''), auth: String((s.keys || {}).auth || '') };
    let valid = pushAllowed(sub.endpoint) && Buffer.from(sub.auth, 'base64url').length === 16;
    try {
      const probe = crypto.createECDH('prime256v1');
      probe.generateKeys();
      probe.computeSecret(Buffer.from(sub.p256dh, 'base64url')); // throws if this is not a real key
    } catch { valid = false; }
    if (!valid) fail('Bad subscription');
    removeSub(sub.endpoint); // a device belongs to whoever logged in on it last
    const mine = ownSubs(user);
    if (mine.length >= 10) mine.shift();
    db.push.subs[user] = [...mine, sub];
    save();
    return {};
  },

  pushUnsubscribe(body) {
    const user = currentUser(body);
    if (ownSubs(user).some((s) => s.endpoint === body.endpoint)) {
      removeSub(String(body.endpoint));
      save();
    }
    return {};
  },

  // Muting is saved on the account, so it follows the user to every device
  mute(body) {
    const account = db.users[currentUser(body)];
    const key = String(body.key);
    if (!/^(u:[A-Za-z0-9_]{3,20}|g:[0-9a-f-]{36})$/.test(key)) fail('Bad request');
    const muted = new Set(account.muted || []);
    if (body.muted) {
      if (muted.size >= 200) fail('Too many muted chats');
      muted.add(key);
    } else muted.delete(key);
    account.muted = [...muted];
    save();
    return {};
  },

  vote(body) {
    const name = currentUser(body);
    const m = visibleMessage(body.id, name);
    if (!m.poll) fail('This is not a poll');
    if (m.poll.closed) fail('This poll is closed');
    const index = Number(body.option);
    const option = (Number.isInteger(index) && m.poll.options[index]) || fail('No such option');
    const had = option.votes.includes(name);
    if (!m.poll.multi) for (const o of m.poll.options) if (o !== option) o.votes = o.votes.filter((v) => v !== name);
    option.votes = had ? option.votes.filter((v) => v !== name) : [...option.votes, name];
    save();
    return {};
  },

  closePoll(body) {
    const name = currentUser(body);
    const m = visibleMessage(body.id, name);
    if (!m.poll) fail('This is not a poll');
    if (m.from !== name) fail('Only the person who made the poll can close it');
    m.poll.closed = true;
    save();
    return {};
  },

  typing(body) {
    const name = currentUser(body);
    if (body.group) myGroup(body, name);
    else { findUser(body.with); if (body.with === name) fail('You cannot message yourself'); }
    const key = talkKey(name, body);
    if (!typing.has(key)) typing.set(key, new Map());
    typing.get(key).set(name, Date.now());
    return {};
  },

  react(body) {
    const name = currentUser(body);
    if (!REACTIONS.includes(body.emoji)) fail('That reaction is not available');
    const m = visibleMessage(body.id, name);
    m.reactions ||= {};
    const who = (m.reactions[body.emoji] ||= []);
    const at = who.indexOf(name);
    if (at >= 0) who.splice(at, 1); else who.push(name);
    if (!who.length) delete m.reactions[body.emoji];
    if (!Object.keys(m.reactions).length) delete m.reactions;
    save();
    return {};
  },

  // People can remove their own messages for everyone
  deleteMessage(body) {
    const name = currentUser(body);
    const m = visibleMessage(body.id, name);
    if (m.from !== name) fail('You can only delete your own messages');
    dropMessage(m);
    save();
    return {};
  },

  setTimer(body) {
    const name = currentUser(body);
    const seconds = Number(body.seconds);
    if (seconds !== 0 && !Object.hasOwn(TIMERS, seconds)) fail('Pick a time from the list');
    let key;
    if (body.group) { myGroup(body, name); key = 'g:' + body.group; }
    else { findUser(body.with); if (body.with === name) fail('You cannot message yourself'); key = talkKey(name, body); }
    if (seconds) db.timers[key] = seconds; else delete db.timers[key];
    save();
    say(body, name, seconds ? `${name} made new messages disappear after ${TIMERS[seconds]}` : `${name} turned off disappearing messages`);
    return {};
  },

  forward(body) {
    const from = currentUser(body);
    const src = visibleMessage(body.id, from);
    if (src.poll) fail('Polls cannot be forwarded');
    const message = { id: crypto.randomUUID(), from, text: src.text || '', time: new Date().toISOString(), fwd: src.fwd || src.from };
    if (body.group) { message.group = myGroup(body, from).id; message.readBy = [from]; }
    else {
      findUser(body.with);
      if (body.with === from) fail('You cannot message yourself');
      message.to = body.with; message.read = false;
    }
    if (src.file) { message.file = copyUpload(src.file, from); if (src.voice) message.voice = src.voice; }
    if (src.gif) message.gif = { ...src.gif };
    if (!message.text && !message.file && !message.gif) fail('Nothing to forward');
    post(message);
    return {};
  },

  star(body) {
    const name = currentUser(body);
    const m = visibleMessage(body.id, name);
    const list = (db.users[name].stars ||= []);
    const at = list.indexOf(m.id);
    if (body.starred && at < 0) {
      if (list.length >= 200) fail('You can star up to 200 messages');
      list.push(m.id);
    } else if (!body.starred && at >= 0) list.splice(at, 1);
    save();
    return {};
  },

  // My starred messages, newest star first
  stars(body) {
    const name = currentUser(body);
    const list = (db.users[name].stars ||= []);
    const items = [];
    for (const id of [...list].reverse()) {
      let m;
      try { m = visibleMessage(id, name); } catch { continue; } // deleted, or I left that chat
      const g = m.group && db.groups.find((x) => x.id === m.group);
      items.push({ id: m.id, from: m.from, time: m.time, text: describe(m).slice(0, 140),
        ...(g ? { group: g.id, chat: g.name } : { chat: m.from === name ? m.to : m.from, with: m.from === name ? m.to : m.from }) });
    }
    db.users[name].stars = list.filter((id) => db.messages.some((m) => m.id === id)); // forget deleted ones
    return { items };
  },

  pinMessage(body) {
    const name = currentUser(body);
    const m = visibleMessage(body.id, name);
    if (body.pinned) {
      if (!m.pinned) {
        if (db.messages.filter((x) => x.pinned && sameTalk(x, m)).length >= 10) fail('You can pin up to 10 messages in a chat. Unpin one first');
        m.pinned = { by: name, time: new Date().toISOString() };
      }
    } else delete m.pinned;
    save();
    return {};
  },

  // People can fix typos in their own text messages. Edits are labelled "edited"
  editMessage(body) {
    const name = currentUser(body);
    const m = visibleMessage(body.id, name);
    if (m.from !== name) fail('You can only edit your own messages');
    if (m.poll || m.voice || m.gif) fail('This kind of message cannot be edited');
    const text = String(body.text ?? '').trim();
    if (!text) fail('A message cannot be empty. Delete it instead');
    if (text.length > 500) fail('Messages can be up to 500 characters');
    if (text !== m.text) {
      m.text = text;
      m.editedByUser = new Date().toISOString();
      delete m.preview; // the old link preview would no longer match
      previewImages.delete(m.id);
      save();
      attachPreview(m).catch(() => {});
    }
    return {};
  },

  // Finds messages in all of my chats
  search(body) {
    const name = currentUser(body);
    const q = String(body.q ?? '').trim().toLowerCase();
    if (q.length < 2) return { results: [] };
    if (q.length > 50) fail('Search for up to 50 characters');
    purgeExpired();
    const groups = new Map(db.groups.filter((g) => g.members.includes(name)).map((g) => [g.id, g.name]));
    const results = [];
    for (let i = db.messages.length - 1; i >= 0 && results.length < 30; i--) {
      const m = db.messages[i];
      if (m.group ? !groups.has(m.group) : m.from !== name && m.to !== name) continue;
      const text = describe(m);
      if (!text.toLowerCase().includes(q)) continue;
      results.push({
        id: m.id, from: m.from, time: m.time, text: text.slice(0, 140),
        ...(m.group ? { group: m.group, chat: groups.get(m.group) } : { chat: m.from === name ? m.to : m.from, with: m.from === name ? m.to : m.from }),
      });
    }
    return { results };
  },

  profile(body) {
    currentUser(body);
    const name = String(body.username);
    findUser(name);
    return { username: name, ...publicProfile(name) };
  },

  setProfile(body) {
    const name = currentUser(body);
    const emoji = clean(body.emoji, 16);
    if (emoji && (letters(emoji) > 2 || /[A-Za-z0-9]/.test(emoji))) fail('Pick one emoji for your picture');
    const color = body.color === null || body.color === '' ? null : hueOf(Number(body.color));
    const banner = body.banner === null || body.banner === '' ? null : hueOf(Number(body.banner));
    if (body.color !== null && body.color !== '' && body.color !== undefined && color === null) fail('Bad colour');
    if (body.banner !== null && body.banner !== '' && body.banner !== undefined && banner === null) fail('Bad colour');
    const profile = { emoji, color, banner, status: clean(body.status, 40), pronouns: clean(body.pronouns, 20), bio: String(body.bio ?? '').replace(/[\u0000-\u0009\u000b-\u001f\u007f]/g, '').replace(/\n{3,}/g, '\n\n').trim().slice(0, 190) };
    db.users[name].profile = profile;
    save();
    return publicProfile(name);
  },

  // ---------- Admin ----------
  adminList(body) {
    checkAdmin(body);
    return {
      users: Object.entries(db.users).map(([username, u]) => ({ username, banned: !!u.banned })),
      messages: db.messages.slice(-100).reverse().map((m) => ({
        ...m,
        text: m.text || (m.voice || m.poll || m.gif ? describe(m) : ''),
        to: m.group ? '#' + (db.groups.find((g) => g.id === m.group)?.name || 'deleted group') : m.to,
        fileName: m.file && db.files[m.file]?.name,
      })),
    };
  },

  adminBan(body) {
    checkAdmin(body);
    findUser(body.username).banned = !!body.banned;
    if (body.banned) {
      sessions.deleteUser(body.username);
      delete db.push.subs[body.username];
    }
    save();
    return {};
  },

  // Edited messages are always labelled, so nobody is fooled about who wrote what
  adminEdit(body) {
    checkAdmin(body);
    const message = db.messages.find((m) => m.id === body.id) || fail('Message not found');
    const text = String(body.text || '').trim();
    if (!text || text.length > 500) fail('Messages must be 1 to 500 characters');
    message.text = text;
    message.edited = true;
    delete message.preview; // the old link preview would no longer match
    previewImages.delete(message.id);
    save();
    return {};
  },

  adminDelete(body) {
    checkAdmin(body);
    dropMessage(db.messages.find((m) => m.id === body.id) || fail('Message not found'));
    save();
    return {};
  },
};

// ---------- Server ----------
function upload(req, res, url, send) {
  let user;
  try { user = currentUser({ token: url.searchParams.get('token') }); }
  catch (error) { return send(401, 'application/json', JSON.stringify({ error: error.message })); }
  const reject = (status, error) => {
    res.writeHead(status, { 'Content-Type': 'application/json', Connection: 'close' });
    res.end(JSON.stringify({ error }));
  };
  const length = Number(req.headers['content-length']);
  if (!(length > 0)) return reject(411, 'Choose a file with some content');
  if (length > MAX_FILE) return reject(413, 'Files can be up to 5 MB');
  const chunks = [];
  let size = 0;
  req.on('data', (chunk) => {
    size += chunk.length;
    if (size > MAX_FILE) req.destroy();
    else chunks.push(chunk);
  });
  req.on('end', () => {
    try {
      const used = Object.values(db.files).reduce((sum, f) => sum + f.size, 0);
      if (used + size > MAX_STORAGE) return reject(507, 'The server is out of file space');
      const name = path.basename(String(url.searchParams.get('name') || 'file').replace(/\\/g, '/'))
        .replace(/[\u0000-\u001f"<>|:*?]/g, '').slice(-100) || 'file';
      const id = crypto.randomUUID();
      fs.mkdirSync(UPLOAD_DIR, { recursive: true });
      fs.writeFileSync(path.join(UPLOAD_DIR, id), Buffer.concat(chunks));
      db.files[id] = { name, size, owner: user, used: false, time: new Date().toISOString() };
      save();
      send(200, 'application/json', JSON.stringify({ id }));
    } catch (error) {
      reject(500, 'Could not save the file: ' + error.message);
    }
  });
}

function download(url, req, res, send) {
  const id = url.pathname.slice('/file/'.length);
  let user;
  try { user = currentUser({ token: url.searchParams.get('token') }); }
  catch { return send(403, 'text/plain', 'Please log in'); }
  const message = Object.hasOwn(db.files, id) && db.messages.find((m) => m.file === id);
  const status = Object.hasOwn(db.files, id) && !message && db.statuses.find((st) => st.file === id);
  const allowed = message ? (message.group
    ? db.groups.find((g) => g.id === message.group)?.members.includes(user)
    : message.from === user || message.to === user)
    : status && statusVisible(status, user, contactsOf(user));
  if (!allowed) return send(404, 'text/plain', 'Not found');
  const name = db.files[id].name;
  const image = imageType(name);
  const audio = message?.voice && audioType(name); // only voice messages play inline
  const data = fs.readFileSync(path.join(UPLOAD_DIR, id));
  const headers = {
    'Content-Type': image || audio || 'application/octet-stream',
    'Content-Disposition': `${image || audio ? 'inline' : 'attachment'}; filename*=UTF-8''${encodeURIComponent(name)}`,
    'X-Content-Type-Options': 'nosniff',
    'Content-Security-Policy': 'sandbox',
    'Cache-Control': 'private',
    'Accept-Ranges': 'bytes',
  };
  // Browsers (Safari especially) fetch audio in pieces and need Range support
  const range = /^bytes=(\d*)-(\d*)$/.exec(req.headers.range || '');
  if (range && (range[1] || range[2])) {
    let start = range[1] === '' ? Math.max(0, data.length - Number(range[2])) : Number(range[1]);
    const end = range[1] === '' || range[2] === '' ? data.length - 1 : Math.min(Number(range[2]), data.length - 1);
    if (start >= data.length || start > end) {
      res.writeHead(416, { 'Content-Range': `bytes */${data.length}` });
      return res.end();
    }
    res.writeHead(206, { ...headers, 'Content-Range': `bytes ${start}-${end}/${data.length}`, 'Content-Length': end - start + 1 });
    return res.end(data.subarray(start, end + 1));
  }
  res.writeHead(200, { ...headers, 'Content-Length': data.length });
  res.end(data);
}

async function previewImage(url, res, send) {
  const id = url.pathname.slice('/preview-image/'.length);
  let user;
  try { user = currentUser({ token: url.searchParams.get('token') }); }
  catch { return send(403, 'text/plain', 'Please log in'); }
  let message = null;
  try { message = visibleMessage(id, user); } catch { /* not theirs */ }
  if (!message) return send(404, 'text/plain', 'Not found');
  let picture = previewImages.get(id);
  // After a restart the picture is gone from memory: fetch it again from the saved address
  if (!picture && message.preview?.imageUrl) {
    try { picture = await loadPreviewImage(id, message.preview.imageUrl); } catch { /* gone */ }
  }
  if (!picture) return send(404, 'text/plain', 'Not found');
  res.writeHead(200, { 'Content-Type': picture.type, 'Content-Length': picture.body.length, 'X-Content-Type-Options': 'nosniff', 'Content-Security-Policy': 'sandbox', 'Cache-Control': 'private, max-age=86400' });
  res.end(picture.body);
}

// ---------- Service worker, app manifest and icons ----------
// The service worker is what lets the browser show a notification while BlueChat is closed.
const SERVICE_WORKER = String.raw`
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', (event) => event.waitUntil(self.clients.claim()));

self.addEventListener('push', (event) => {
  let data = {};
  try { data = event.data.json(); } catch (error) { /* no readable message */ }
  event.waitUntil((async () => {
    const windows = await self.clients.matchAll({ type: 'window', includeUncontrolled: true });
    // If BlueChat is open and in front, the page already shows the message
    if (windows.some((w) => w.visibilityState === 'visible' && w.focused)) return;
    await self.registration.showNotification(data.title || 'BlueChat', {
      body: data.body || 'New message',
      tag: data.tag,
      renotify: true,
      icon: '/icon-192.png',
      badge: '/icon-192.png',
      data: data.open || {},
    });
  })());
});

self.addEventListener('notificationclick', (event) => {
  event.notification.close();
  const open = event.notification.data || {};
  event.waitUntil((async () => {
    const windows = await self.clients.matchAll({ type: 'window', includeUncontrolled: true });
    if (windows.length) {
      windows[0].postMessage({ open });
      return windows[0].focus();
    }
    return self.clients.openWindow('/#open=' + encodeURIComponent(JSON.stringify(open)));
  })());
});
`;

const MANIFEST = JSON.stringify({
  name: 'BlueChat',
  short_name: 'BlueChat',
  start_url: '/',
  display: 'standalone',
  background_color: '#0e1729',
  theme_color: '#0e1729',
  icons: [
    { src: '/icon-192.png', sizes: '192x192', type: 'image/png', purpose: 'any maskable' },
    { src: '/icon-512.png', sizes: '512x512', type: 'image/png', purpose: 'any maskable' },
  ],
});

const ICONS = {
  192: Buffer.from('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', 'base64'),
  512: Buffer.from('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', 'base64'),
};

http.createServer((req, res) => {
  const send = (status, type, text) => {
    res.writeHead(status, { 'Content-Type': type });
    res.end(text);
  };
  let url;
  try { url = new URL(req.url, 'http://localhost'); } catch { return send(400, 'text/plain', 'Bad request'); }

  if (req.method === 'GET' && url.pathname === '/')
    return send(200, 'text/html; charset=utf-8', fs.readFileSync(path.join(__dirname, 'index.html')));
  if (req.method === 'GET' && url.pathname.startsWith('/file/')) return download(url, req, res, send);
  if (req.method === 'GET' && url.pathname.startsWith('/preview-image/')) return previewImage(url, res, send).catch(() => send(404, 'text/plain', 'Not found'));
  if (req.method === 'POST' && url.pathname === '/upload') return upload(req, res, url, send);

  if (req.method === 'GET' && url.pathname === '/sw.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-cache', 'Service-Worker-Allowed': '/' });
    return res.end(SERVICE_WORKER);
  }
  if (req.method === 'GET' && url.pathname === '/manifest.webmanifest')
    return send(200, 'application/manifest+json', MANIFEST);
  const icon = /^\/icon-(192|512)\.png$/.exec(url.pathname);
  if (req.method === 'GET' && icon) {
    res.writeHead(200, { 'Content-Type': 'image/png', 'Cache-Control': 'public, max-age=86400' });
    return res.end(ICONS[icon[1]]);
  }

  const name = url.pathname.replace('/api/', '');
  if (req.method !== 'POST' || !Object.hasOwn(actions, name) ||
      req.headers['content-type'] !== 'application/json')
    return send(404, 'text/plain', 'Not found');

  let raw = '';
  let tooBig = false;
  req.on('data', (chunk) => {
    if (tooBig) return;
    raw += chunk;
    if (raw.length > 10000) {
      tooBig = true;
      res.writeHead(413, { 'Content-Type': 'application/json', Connection: 'close' });
      res.end(JSON.stringify({ error: 'That request is too large' }));
    }
  });
  req.on('end', () => {
    if (tooBig) return;
    const failed = (error) => {
      if (!(error instanceof Problem) && !(error instanceof SyntaxError)) console.error(error);
      send(400, 'application/json', JSON.stringify({ error: error instanceof Problem ? error.message : 'Bad request' }));
    };
    try {
      const out = actions[name](cleanNames(JSON.parse(raw)));
      // A few actions (the GIF library) wait for another website
      if (out && typeof out.then === 'function') out.then((v) => send(200, 'application/json', JSON.stringify(v)), failed);
      else send(200, 'application/json', JSON.stringify(out));
    } catch (error) { failed(error); }
  });
}).listen(PORT, HOST, () => console.log(`BlueChat running at http://localhost:${PORT}`));
