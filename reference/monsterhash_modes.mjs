// MonsterHash v1.0 and its modes in JavaScript (BigInt), for browsers, Node and
// React Native.  A line-by-line port of reference/monsterhash_v10.py and
// reference/monsterhash_modes.py; correct when it reproduces kat_v10.json and
// kat_modes.json.  Not constant time: BigInt arithmetic branches on data, so do not
// use this port to process long-term secrets on a shared machine.

const P = (1n << 127n) - 1n;
const M = P >> 1n;
const W = 127n;
const R = 16;
const RATE = 30;
const MASK127 = (1n << 127n) - 1n;
const LOW120 = (1n << 120n) - 1n;
const M64 = (1n << 64n) - 1n;
const GOLDEN = 0x9E3779B97F4A7C15n;
const RC = [0x58b90bfbea0fn, 0x5dbf8d3bf104n, 0xb17216b029cfn, 0x52670afbef35n, 0x102efd570b3f8n,
  0x4767bede72e4n, 0xf022e0a2607dn, 0xb4a2c4f08fban, 0x18b351f94beefn, 0xb7f3aa6d04bc4n,
  0x51bc4be2a12bdbn, 0x2074077f6b647aan, 0xc22ff971886b6d0n];

const mod = (x) => ((x % P) + P) % P;

// ---------------------------------------------------------------- round keys
const roundKey = (i) => (RC[i % 13] ^ (BigInt(i) * GOLDEN)) & M64;
const shiftOf = (i) => ((roundKey(i) >> 18n) % 118n) + 5n;
const matMul = (A, B) => [mod(A[0] * B[0] + A[1] * B[2]), mod(A[0] * B[1] + A[1] * B[3]),
  mod(A[2] * B[0] + A[3] * B[2]), mod(A[2] * B[1] + A[3] * B[3])];
const sPow = (n) => [[1n, 0n, 0n, 1n], [0n, P - 1n, 1n, 0n], [P - 1n, 0n, 0n, P - 1n], [0n, 1n, P - 1n, 0n]][n % 4];
const action = (rk) => matMul(sPow(Number(rk & 3n) + 1), [1n, mod(((rk >> 2n) & 0xFFFFn) + 1n), 0n, 1n]);
const KEYS = Array.from({ length: R }, (_, i) => [action(roundKey(i)), shiftOf(i)]);

// ---------------------------------------------------------------- the round
const absHalf = (x) => (x >= M ? x - M : M - x);
function fold(x, y) {
  const hx = absHalf(x), hy = absHalf(y);
  return [mod(hx * hx - hy * hy + x), mod(2n * hx * hy + y)];
}
const xorRepair = (b, X) => { const t = b ^ X; return t === P ? b : t; };
const rotl = (x, s) => ((x << s) | (x >> (W - s))) & MASK127;

function roundFn(s, i) {
  const [A, sh] = KEYS[i];
  let [a, b, c, d] = s;
  [a, b, c, d] = [mod(a * A[0] + b * A[2]), mod(a * A[1] + b * A[3]),
    mod(c * A[0] + d * A[2]), mod(c * A[1] + d * A[3])];
  for (let k = 0; k < 4; k++) {
    const [fx, fy] = fold(c, d);
    [a, b, c, d] = [c, d, mod(a + fx), mod(b + fy)];
  }
  const [fx, fy] = fold(b, d);
  const a2 = mod(a + c * 196883n + fx);
  const b2 = xorRepair(b, mod(d * 744n));
  const c2 = mod(c + a2 * 143n + fy);
  const d2 = xorRepair(d, mod(b2 * 168n));
  return [rotl(a2, sh), b2, c2, rotl(d2, W - sh)];
}

export function permute(s) {
  for (let i = 0; i < R; i++) s = roundFn(s, i);
  return s;
}

// ---------------------------------------------------------------- bytes
const leToBig = (u8) => { let v = 0n; for (let i = u8.length - 1; i >= 0; i--) v = (v << 8n) | BigInt(u8[i]); return v; };
const bigToLe = (v, n) => { const o = new Uint8Array(n); for (let i = 0; i < n; i++) { o[i] = Number(v & 0xFFn); v >>= 8n; } return o; };
const cat = (...xs) => { const o = new Uint8Array(xs.reduce((n, x) => n + x.length, 0)); let k = 0; for (const x of xs) { o.set(x, k); k += x.length; } return o; };
const ascii = (s) => new TextEncoder().encode(s);
const enc = (x) => cat(bigToLe(BigInt(x.length), 8), x);
const keyblock = (k) => { const e = enc(k); return cat(e, new Uint8Array((RATE - (e.length % RATE)) % RATE)); };

export const TAGS = { hash: 'MonsterHash-1.0', xof: 'MonsterXOF-1.0', mac: 'MonsterMAC-1.0', kdf: 'MonsterKDF-1.0', stream: 'MonsterSTR-1.0' };

// ---------------------------------------------------------------- the sponge
export class Sponge {
  constructor(tag, length) {
    this.s = [0n, 0n, leToBig(ascii(tag)), BigInt(length)];
    this.buf = new Uint8Array(0); this.squeezing = false; this.out = new Uint8Array(0);
  }
  copy() { const c = Object.create(Sponge.prototype); Object.assign(c, this); c.s = [...this.s]; return c; }
  block(b) {
    const [a, bb, c, d] = this.s;
    this.s = permute([mod(a + leToBig(b.subarray(0, 15))), mod(bb + leToBig(b.subarray(15, 30))), c, d]);
  }
  absorb(data) {
    if (this.squeezing) throw new Error('absorb after squeeze');
    this.buf = cat(this.buf, data);
    while (this.buf.length >= RATE) { this.block(this.buf.subarray(0, RATE)); this.buf = this.buf.slice(RATE); }
    return this;
  }
  finish() {
    const last = new Uint8Array(RATE); last.set(this.buf); last[this.buf.length] = 1;
    this.buf = new Uint8Array(0); this.block(last); this.squeezing = true;
  }
  emit() { return cat(bigToLe(this.s[0] & LOW120, 15), bigToLe(this.s[1] & LOW120, 15)); }
  rateWords() { if (!this.squeezing) this.finish(); return [this.s[0], this.s[1]]; }
  squeeze(n) {
    if (!this.squeezing) { this.finish(); this.out = this.emit(); }
    const res = new Uint8Array(n); let k = 0;
    while (k < n) {
      if (this.out.length === 0) { this.s = permute(this.s); this.out = this.emit(); }
      const t = Math.min(n - k, this.out.length);
      res.set(this.out.subarray(0, t), k); k += t; this.out = this.out.slice(t);
    }
    return res;
  }
}

// ---------------------------------------------------------------- the modes
export function hash256(msg) {
  const [a, b] = new Sponge(TAGS.hash, 32).absorb(msg).rateWords();
  return cat(bigToLe(a, 16), bigToLe(b, 16));
}
export function xof(data, length, custom = new Uint8Array(0)) {
  if (length < 1) throw new Error('length must be at least 1 byte');
  return new Sponge(TAGS.xof, length).absorb(enc(custom)).absorb(data).squeeze(length);
}
export const xofReader = (data, custom = new Uint8Array(0)) => new Sponge(TAGS.xof, 0).absorb(enc(custom)).absorb(data);
function keyed(tag, key, length) {
  if (key.length < 16) throw new Error('key must be at least 16 bytes');
  return new Sponge(tag, length).absorb(keyblock(key));
}
export function mac(key, msg, length = 32, custom = new Uint8Array(0)) {
  if (length < 1) throw new Error('length must be at least 1 byte');
  return keyed(TAGS.mac, key, length).absorb(enc(custom)).absorb(msg).squeeze(length);
}
export function kdf(key, info = new Uint8Array(0), length = 32, custom = new Uint8Array(0), salt = new Uint8Array(0)) {
  if (length < 1) throw new Error('length must be at least 1 byte');
  return keyed(TAGS.kdf, key, length).absorb(enc(custom)).absorb(enc(salt)).absorb(info).squeeze(length);
}
export const streamReader = (key, nonce, custom = new Uint8Array(0)) => keyed(TAGS.stream, key, 0).absorb(enc(custom)).absorb(enc(nonce));
export const stream = (key, nonce, length, custom) => streamReader(key, nonce, custom).squeeze(length);
// Encrypt-then-MAC recipe, wire format nonce (16) || ciphertext || tag (32).
const AEAD_CUSTOM = ascii('MonsterAEAD-1.0');
const aeadKeys = (key) => [kdf(key, ascii('enc'), 32, AEAD_CUSTOM), kdf(key, ascii('mac'), 32, AEAD_CUSTOM)];
const xorInto = (data, ks) => data.map((x, i) => x ^ ks[i]);
export function aeadEncrypt(key, nonce, pt, ad = new Uint8Array(0)) {
  if (nonce.length !== 16) throw new Error('nonce must be 16 bytes');
  const [ke, km] = aeadKeys(key);
  const ct = xorInto(pt, stream(ke, nonce, pt.length));
  return cat(nonce, ct, mac(km, cat(enc(nonce), enc(ad), ct), 32));
}
export function aeadDecrypt(key, pkt, ad = new Uint8Array(0)) {
  if (pkt.length < 48) throw new Error('packet too short');
  const nonce = pkt.subarray(0, 16), ct = pkt.subarray(16, pkt.length - 32), tag = pkt.subarray(pkt.length - 32);
  const [ke, km] = aeadKeys(key);
  const want = mac(km, cat(enc(nonce), enc(ad), ct), 32);
  let diff = 0; for (let i = 0; i < 32; i++) diff |= want[i] ^ tag[i];
  if (diff !== 0) throw new Error('authentication failed');
  return xorInto(ct, stream(ke, nonce, ct.length));
}
export function monsterHash(data, outputBits = 256) {
  if (outputBits === 256) return hash256(data);
  if (outputBits <= 0 || outputBits % 8) throw new Error('outputBits must be a positive multiple of 8');
  return xof(data, outputBits / 8);
}
export const hex = (u8) => Array.from(u8, (x) => x.toString(16).padStart(2, '0')).join('');
export const fromHex = (h) => Uint8Array.from(h.match(/../g) || [], (x) => parseInt(x, 16));
export { ascii };
