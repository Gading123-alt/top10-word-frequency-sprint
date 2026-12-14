// Fastest Top-10 Word Frequency Sprint in Node.
//
// Strategy: scan the input bytes once. A word of at most 11 letters packs
// exactly into a base-27 integer (digits 1..26, left-aligned in 11 places),
// which is unique per word and orders numerically exactly as the words order
// lexicographically, prefix words first. Packed words are counted in a
// custom open-addressing table (Float64 keys, Int32 count<<4|length), so no
// string is allocated per occurrence. Words longer than 11 letters are
// counted in a Map over a lazily decoded latin1 text, where the engine's
// native string hashing beats byte-by-byte comparison of long shared
// prefixes; if long words dominate the bytes seen, the scan restarts on a
// native regex path instead. Selection keeps the best ten entries ordered by
// count descending, then word ascending, comparing packed keys numerically.

import { readFileSync, readdirSync, writeFileSync } from 'node:fs';

const POW = [1, 27, 729, 19683, 531441, 14348907, 387420489, 10460353203,
  282429536481, 7625597484987, 205891132094649, 5559060566555523];

function decodeKey(key, len) {
  let s = '';
  for (let p = 0; p < len; p++) {
    const place = POW[10 - p];
    const d = Math.floor(key / place);
    s += String.fromCharCode(96 + d);
    key -= d * place;
  }
  return s;
}

// Native path for texts dominated by long words: regex match + Map count.
function matchPath(buf) {
  const text = buf.toString('latin1');
  const map = new Map();
  for (const w of text.match(/[a-z]+/g) || []) map.set(w, (map.get(w) || 0) + 1);
  const best = [];
  for (const [w, c] of map) {
    if (best.length === 10) {
      const last = best[9];
      if (c < last[1] || (c === last[1] && w > last[0])) continue;
    }
    let j = best.length;
    while (j > 0 && (best[j - 1][1] < c || (best[j - 1][1] === c && best[j - 1][0] > w))) j--;
    best.splice(j, 0, [w, c]);
    if (best.length > 10) best.length = 10;
  }
  let out = '';
  for (const [w, c] of best) out += w + ' ' + c + '\n';
  return out;
}

function solve(buf) {
  const b = new Uint8Array(buf.buffer, buf.byteOffset, buf.length);
  const n = b.length;
  let cap = 4096;
  while (cap < n / 4 && cap < 262144) cap <<= 1;
  let keys = new Float64Array(cap);
  let vals = new Int32Array(cap);
  let mask = cap - 1;
  let distinct = 0;
  let slots = new Int32Array(Math.min(cap, 32768));
  let slotCount = 0;
  let longMap = null, text = null;
  let longCount = 0, longBytes = 0;

  let i = 0;
  while (i < n) {
    let c = b[i];
    if (c < 97) { i++; continue; }
    const start = i;
    let key = 0, len = 0;
    while (i < n && (c = b[i]) >= 97) { key = key * 27 + (c - 96); len++; i++; }
    if (len > 11) {
      longBytes += len;
      if (++longCount % 256 === 0 && longBytes * 2 > i) return matchPath(buf);
      if (text === null) { text = buf.toString('latin1'); longMap = new Map(); }
      const w = text.substring(start, i);
      longMap.set(w, (longMap.get(w) || 0) + 1);
      continue;
    }
    key *= POW[11 - len];
    let h = Math.imul((key / 65536 | 0) ^ (key | 0), 2654435761) & mask;
    for (;;) {
      const k = keys[h];
      if (k === key) { vals[h] += 16; break; }
      if (k === 0) {
        keys[h] = key; vals[h] = 16 | len;
        if (slotCount === slots.length) {
          const bigger = new Int32Array(slots.length * 2);
          bigger.set(slots); slots = bigger;
        }
        slots[slotCount++] = h;
        if (++distinct > cap * 0.7) {
          const oldKeys = keys, oldVals = vals;
          cap <<= 1; mask = cap - 1;
          keys = new Float64Array(cap);
          vals = new Int32Array(cap);
          slotCount = 0;
          if (slots.length < distinct) slots = new Int32Array(distinct * 2);
          for (let q = 0; q < oldKeys.length; q++) {
            const kk = oldKeys[q];
            if (kk === 0) continue;
            let hh = Math.imul((kk / 65536 | 0) ^ (kk | 0), 2654435761) & mask;
            while (keys[hh] !== 0) hh = (hh + 1) & mask;
            keys[hh] = kk; vals[hh] = oldVals[q];
            slots[slotCount++] = hh;
          }
        }
        break;
      }
      h = (h + 1) & mask;
    }
  }

  const best = []; // [count, key, word|null, len]
  let worstCount = -1; // count of best[9] once best is full
  for (let s = 0; s < slotCount; s++) {
    const h = slots[s];
    const v = vals[h];
    const count = v >> 4, key = keys[h];
    if (count < worstCount) continue;
    if (best.length === 10) {
      const last = best[9];
      if (count === last[0]) {
        if (last[2] === null) { if (key > last[1]) continue; }
        else if (decodeKey(key, v & 15) > last[2]) continue;
      }
    }
    let j = best.length;
    while (j > 0) {
      const prev = best[j - 1];
      if (prev[0] > count) break;
      if (prev[0] === count) {
        if (prev[2] === null) { if (prev[1] < key) break; }
        else if (prev[2] < decodeKey(key, v & 15)) break;
      }
      j--;
    }
    best.splice(j, 0, [count, key, null, v & 15]);
    if (best.length > 10) best.length = 10;
    if (best.length === 10) worstCount = best[9][0];
  }
  if (longMap) {
    for (const [w, count] of longMap) {
      if (best.length === 10) {
        const last = best[9];
        if (count < last[0]) continue;
        if (count === last[0]) {
          const lw = last[2] !== null ? last[2] : decodeKey(last[1], last[3]);
          if (w > lw) continue;
        }
      }
      let j = best.length;
      while (j > 0) {
        const prev = best[j - 1];
        if (prev[0] > count) break;
        if (prev[0] === count) {
          const pw = prev[2] !== null ? prev[2] : decodeKey(prev[1], prev[3]);
          if (pw < w) break;
        }
        j--;
      }
      best.splice(j, 0, [count, 0, w, w.length]);
      if (best.length > 10) best.length = 10;
    }
  }
  let out = '';
  for (const e of best) {
    out += (e[2] !== null ? e[2] : decodeKey(e[1], e[3])) + ' ' + e[0] + '\n';
  }
  return out;
}

const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const entries = readdirSync(inputDir);
const name = entries.find((e) => e.endsWith('.in')) || entries[0];
const buf = readFileSync(inputDir + '/' + name);
writeFileSync(outputDir + '/' + name.replace(/\.in$/, '.out'), solve(buf));
