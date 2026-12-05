// BlueChat: a small chat app. Run with: node server.js
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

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
db.files ||= {};
db.sessions ||= {}; // sha256(token) -> { user, time }, kept so restarts do not log everyone out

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

function myGroup(body, name) {
  const group = db.groups.find((g) => g.id === body.group);
  if (!group || !group.members.includes(name)) fail('Group not found');
  return group;
}

const imageType = (name) => IMAGES[path.extname(name).slice(1).toLowerCase()];

function fileInfo(id) {
  const f = db.files[id];
  return f && { id, name: f.name, size: f.size, image: !!imageType(f.name) };
}

function removeFile(id) {
  try { fs.unlinkSync(path.join(UPLOAD_DIR, id)); } catch { /* already gone */ }
  delete db.files[id];
}

function dropMessage(message) {
  db.messages.splice(db.messages.indexOf(message), 1);
  if (message.file && db.files[message.file]) removeFile(message.file);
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

// ---------- Actions ----------
const actions = {
  register({ username, password }) {
    if (typeof username !== 'string' || !/^[A-Za-z0-9_]{3,20}$/.test(username) || username === '__proto__' || username.toUpperCase() === 'ADMIN')
      fail('Username: 3-20 letters, numbers or _');
    if (typeof password !== 'string' || !password) fail('Password is required');
    if (Object.hasOwn(db.users, username)) fail('Username already taken');
    const salt = crypto.randomBytes(16).toString('hex');
    db.users[username] = { salt, hash: hash(password, salt) };
    save();
    return login(username);
  },

  login({ username, password }) {
    const name = String(username);
    const user = Object.hasOwn(db.users, name) ? db.users[name] : null;
    if (!user || hash(String(password), user.salt) !== user.hash)
      fail('Wrong username or password');
    if (user.banned) fail('This account is banned');
    return login(name);
  },

  logout({ token }) {
    sessions.delete(token);
    return {};
  },

  me(body) {
    const username = currentUser(body);
    const chats = new Map(); // chat key -> { name, group?, unread, last }
    for (const g of db.groups)
      if (g.members.includes(username)) chats.set('g:' + g.id, { name: g.name, group: g.id, created: g.created || '', unread: 0, last: null });
    for (const m of db.messages) {
      let chat;
      if (m.group) {
        chat = chats.get('g:' + m.group);
        if (!chat) continue;
        if (!m.readBy.includes(username)) chat.unread++;
      } else if (m.from === username || m.to === username) {
        const other = m.from === username ? m.to : m.from;
        if (!chats.has('u:' + other)) chats.set('u:' + other, { name: other, unread: 0, last: null });
        chat = chats.get('u:' + other);
        if (m.to === username && !m.read) chat.unread++;
      } else continue;
      const text = m.text || (m.file ? '📎 ' + (db.files[m.file]?.name || 'File') : '');
      chat.last = { text: text.slice(0, 80), from: m.from, time: m.time };
    }
    // Newest conversation first
    const sorted = [...chats.values()].sort((a, b) =>
      (b.last?.time || b.created || '').localeCompare(a.last?.time || a.created || ''));
    return { username, chats: sorted };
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
    if (body.fileId) {
      const f = db.files[body.fileId];
      if (!f || f.owner !== from || f.used) fail('The upload expired. Attach the file again');
      f.used = true;
      message.file = body.fileId;
    }
    if (!text && !message.file) fail('Type a message or attach a file');
    db.messages.push(message);
    // Keep the latest 200 messages of each conversation
    const talk = db.messages.filter((m) => message.group
      ? m.group === message.group
      : !m.group && [m.from, m.to].includes(from) && [m.from, m.to].includes(message.to));
    if (talk.length > 200) dropMessage(talk[0]);
    save();
    return {};
  },

  chat(body) {
    const name = currentUser(body);
    let talk, reply;
    if (body.group) {
      const group = myGroup(body, name);
      talk = db.messages.filter((m) => m.group === group.id);
      for (const m of talk) if (!m.readBy.includes(name)) { m.readBy.push(name); m.changed = true; }
      reply = { name: group.name, members: group.members };
    } else {
      const other = String(body.with);
      findUser(other);
      if (other === name) fail('You cannot message yourself');
      talk = db.messages.filter((m) => !m.group && ((m.from === name && m.to === other) || (m.from === other && m.to === name)));
      for (const m of talk) if (m.to === name && !m.read) { m.read = true; m.changed = true; }
      reply = { name: other };
    }
    if (talk.some((m) => m.changed)) {
      for (const m of talk) delete m.changed;
      save();
    }
    return { ...reply, you: name, messages: talk.map((m) => ({ ...m, file: m.file && fileInfo(m.file) })) };
  },

  createGroup(body) {
    const me = currentUser(body);
    const name = String(body.name || '').trim();
    if (!name || name.length > 30) fail('Group name must be 1 to 30 characters');
    const typed = String(body.members || '').split(/[,\s]+/).filter(Boolean);
    const members = [...new Set([me, ...typed.map(realName)])];
    if (members.length < 2) fail('Add at least one other person');
    if (members.length > MAX_MEMBERS) fail('Groups can have up to ' + MAX_MEMBERS + ' people');
    if (db.groups.filter((g) => g.members.includes(me)).length >= 20) fail('You are in too many groups');
    const group = { id: crypto.randomUUID(), name, members, created: new Date().toISOString() };
    db.groups.push(group);
    save();
    return { id: group.id };
  },

  addMember(body) {
    const group = myGroup(body, currentUser(body));
    findUser(body.username);
    if (group.members.includes(body.username)) fail(body.username + ' is already in this group');
    if (group.members.length >= MAX_MEMBERS) fail('Groups can have up to ' + MAX_MEMBERS + ' people');
    group.members.push(body.username);
    save();
    return {};
  },

  leaveGroup(body) {
    const me = currentUser(body);
    const group = myGroup(body, me);
    group.members = group.members.filter((m) => m !== me);
    if (!group.members.length) {
      for (const m of db.messages.filter((m) => m.group === group.id)) dropMessage(m);
      db.groups.splice(db.groups.indexOf(group), 1);
    }
    save();
    return {};
  },

  // ---------- Admin ----------
  adminList(body) {
    checkAdmin(body);
    return {
      users: Object.entries(db.users).map(([username, u]) => ({ username, banned: !!u.banned })),
      messages: db.messages.slice(-100).reverse().map((m) => ({
        ...m,
        to: m.group ? '#' + (db.groups.find((g) => g.id === m.group)?.name || 'deleted group') : m.to,
        fileName: m.file && db.files[m.file]?.name,
      })),
    };
  },

  adminBan(body) {
    checkAdmin(body);
    findUser(body.username).banned = !!body.banned;
    if (body.banned) sessions.deleteUser(body.username);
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

function download(url, res, send) {
  const id = url.pathname.slice('/file/'.length);
  let user;
  try { user = currentUser({ token: url.searchParams.get('token') }); }
  catch { return send(403, 'text/plain', 'Please log in'); }
  const message = Object.hasOwn(db.files, id) && db.messages.find((m) => m.file === id);
  const allowed = message && (message.group
    ? db.groups.find((g) => g.id === message.group)?.members.includes(user)
    : message.from === user || message.to === user);
  if (!allowed) return send(404, 'text/plain', 'Not found');
  const name = db.files[id].name;
  const image = imageType(name);
  res.writeHead(200, {
    'Content-Type': image || 'application/octet-stream',
    'Content-Disposition': `${image ? 'inline' : 'attachment'}; filename*=UTF-8''${encodeURIComponent(name)}`,
    'X-Content-Type-Options': 'nosniff',
    'Content-Security-Policy': 'sandbox',
    'Cache-Control': 'private',
  });
  res.end(fs.readFileSync(path.join(UPLOAD_DIR, id)));
}

http.createServer((req, res) => {
  const send = (status, type, text) => {
    res.writeHead(status, { 'Content-Type': type });
    res.end(text);
  };
  let url;
  try { url = new URL(req.url, 'http://localhost'); } catch { return send(400, 'text/plain', 'Bad request'); }

  if (req.method === 'GET' && url.pathname === '/')
    return send(200, 'text/html; charset=utf-8', fs.readFileSync(path.join(__dirname, 'index.html')));
  if (req.method === 'GET' && url.pathname.startsWith('/file/')) return download(url, res, send);
  if (req.method === 'POST' && url.pathname === '/upload') return upload(req, res, url, send);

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
    try {
      send(200, 'application/json', JSON.stringify(actions[name](cleanNames(JSON.parse(raw)))));
    } catch (error) {
      if (!(error instanceof Problem) && !(error instanceof SyntaxError)) console.error(error);
      send(400, 'application/json', JSON.stringify({ error: error instanceof Problem ? error.message : 'Bad request' }));
    }
  });
}).listen(PORT, HOST, () => console.log(`BlueChat running at http://localhost:${PORT}`));
