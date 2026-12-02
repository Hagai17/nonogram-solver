// Nonogram solver: propagation+DFS for small puzzles; reinforced belief propagation + exact repair for large ones. Deterministic work budgets only.
import { mkdirSync as mkd, readdirSync as rds, readFileSync as rdf, writeFileSync as wrf } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let rs = 987654321;
const rnd = () => { rs ^= rs << 13; rs >>>= 0; rs ^= rs >> 17; rs ^= rs << 5; rs >>>= 0; return rs / 4294967296; };

function mk(b, n) {
  const K = b.length, off = [0];
  for (let j = 0; j < K; j++) off.push(off[j] + b[j] + 1);
  const D = off[K], S = D + 1;
  const e = new Int16Array(S).fill(-1), f = new Int16Array(S).fill(-1);
  for (let j = 0; j < K; j++) for (let r = 0; r <= b[j]; r++) {
    const id = off[j] + r;
    if (r === 0) { e[id] = id; f[id] = id + 1; }
    else if (r < b[j]) f[id] = id + 1;
    else e[id] = off[j + 1];
  }
  e[D] = D;
  const a = new Uint8Array(S);
  a[D] = 1;
  if (K > 0) a[off[K - 1] + b[K - 1]] = 1;
  return { n, S, e, f, a, fb: new Uint8Array((n + 1) * S), bb: new Uint8Array((n + 1) * S), fl: new Int16Array((n + 1) * S), fn: new Int16Array(n + 1), fc: new Float64Array((n + 1) * S), bc: new Float64Array((n + 1) * S) };
}

function sl(L, g, base, st, fo) {
  const n = L.n, S = L.S, F = L.fb, B = L.bb, FL = L.fl, FN = L.fn;
  F.fill(0); F[0] = 1; FL[0] = 0; FN[0] = 1;
  for (let i = 0; i < n; i++) {
    const s = g[base + i * st], rN = (i + 1) * S;
    let c = 0;
    for (let t = 0; t < FN[i]; t++) {
      const q = FL[i * S + t];
      if (s !== 2) { const x = L.f[q]; if (x >= 0 && !F[rN + x]) { F[rN + x] = 1; FL[rN + c++] = x; } }
      if (s !== 1) { const x = L.e[q]; if (x >= 0 && !F[rN + x]) { F[rN + x] = 1; FL[rN + c++] = x; } }
    }
    FN[i + 1] = c;
    if (!c) return 0;
  }
  let ok = false;
  for (let t = 0; t < FN[n]; t++) if (L.a[FL[n * S + t]]) { ok = true; break; }
  if (!ok) return 0;
  B.fill(0);
  for (let s = 0; s < S; s++) B[n * S + s] = L.a[s];
  for (let i = n - 1; i >= 0; i--) {
    const s = g[base + i * st], rB = i * S, rN = (i + 1) * S;
    for (let q = 0; q < S; q++) {
      let v = 0;
      if (s !== 2) { const x = L.f[q]; if (x >= 0 && B[rN + x]) v = 1; }
      if (!v && s !== 1) { const x = L.e[q]; if (x >= 0 && B[rN + x]) v = 1; }
      B[rB + q] = v;
    }
  }
  for (let i = 0; i < n; i++) {
    if (g[base + i * st] !== 0) continue;
    const rF = i * S, rN = (i + 1) * S;
    let cF = false, cE = false;
    for (let t = 0; t < FN[i]; t++) {
      const q = FL[rF + t];
      if (!cF) { const x = L.f[q]; if (x >= 0 && B[rN + x]) cF = true; }
      if (!cE) { const x = L.e[q]; if (x >= 0 && B[rN + x]) cE = true; }
      if (cF && cE) break;
    }
    if (!cF && !cE) return 0;
    if (cF && !cE) fo.push(i, 1);
    else if (cE && !cF) fo.push(i, 2);
  }
  return 1;
}

function prop(P, g, seeds) {
  const q = seeds.slice(), inQ = new Uint8Array(P.H + P.W), fo = [];
  for (const li of q) inQ[li] = 1;
  let hd = 0;
  while (hd < q.length) {
    const li = q[hd++]; inQ[li] = 0;
    const isR = li < P.H, L = isR ? P.rows[li] : P.cols[li - P.H];
    const base = isR ? li * P.W : li - P.H, st = isR ? 1 : P.W;
    fo.length = 0;
    if (!sl(L, g, base, st, fo)) return false;
    for (let t = 0; t < fo.length; t += 2) {
      const idx = base + fo[t] * st;
      if (g[idx] === 0) {
        g[idx] = fo[t + 1];
        const cr = isR ? P.H + fo[t] : fo[t];
        if (!inQ[cr]) { q.push(cr); inQ[cr] = 1; }
      }
    }
  }
  return true;
}

const allL = P => { const a = []; for (let i = 0; i < P.H + P.W; i++) a.push(i); return a; };
let nd = 0, cap = 0, pref = null;

function pick(P, g) {
  const ru = new Int16Array(P.H), cu = new Int16Array(P.W);
  let any = false;
  for (let r = 0; r < P.H; r++) for (let c = 0; c < P.W; c++) if (g[r * P.W + c] === 0) { ru[r]++; cu[c]++; any = true; }
  if (!any) return -1;
  let best = -1, bs = Infinity;
  for (let r = 0; r < P.H; r++) {
    if (!ru[r]) continue;
    for (let c = 0; c < P.W; c++) {
      if (g[r * P.W + c] !== 0) continue;
      const s = ru[r] * 1000 + cu[c];
      if (s < bs) { bs = s; best = r * P.W + c; }
    }
  }
  return best;
}

function dfs(P, g, seeds) {
  if (++nd > cap) throw 0;
  if (!prop(P, g, seeds)) return null;
  const cell = pick(P, g);
  if (cell < 0) return g;
  const r = (cell / P.W) | 0, c = cell % P.W;
  let ord;
  if (pref) ord = [pref[cell], 3 - pref[cell]];
  else {
    let fl = 0, kn = 0;
    for (let x = 0; x < P.W; x++) { const v = g[r * P.W + x]; if (v) { kn++; if (v === 1) fl++; } }
    ord = kn > 0 && fl / kn < 0.35 ? [2, 1] : [1, 2];
  }
  for (const v of ord) {
    const g2 = g.slice();
    g2[cell] = v;
    const res = dfs(P, g2, [r, P.H + c]);
    if (res) return res;
  }
  return null;
}

function lm(L, q, out) {
  const n = L.n, S = L.S, F = L.fc, B = L.bc;
  F.fill(0); B.fill(0); F[0] = 1;
  for (let i = 0; i < n; i++) {
    const qf = q[i], qe = 1 - qf, rC = i * S, rN = (i + 1) * S;
    let mx = 0;
    for (let s = 0; s < S; s++) {
      const cv = F[rC + s];
      if (!cv) continue;
      const nf = L.f[s];
      if (nf >= 0 && qf > 0) { F[rN + nf] += cv * qf; if (F[rN + nf] > mx) mx = F[rN + nf]; }
      const ne = L.e[s];
      if (ne >= 0 && qe > 0) { F[rN + ne] += cv * qe; if (F[rN + ne] > mx) mx = F[rN + ne]; }
    }
    if (!mx) return false;
    const iv = 1 / mx;
    for (let s = 0; s < S; s++) F[rN + s] *= iv;
  }
  let tot = 0;
  for (let s = 0; s < S; s++) if (L.a[s]) tot += F[n * S + s];
  if (!tot) return false;
  for (let s = 0; s < S; s++) B[n * S + s] = L.a[s];
  for (let i = n - 1; i >= 0; i--) {
    const qf = q[i], qe = 1 - qf, rB = i * S, rN = (i + 1) * S;
    let mx = 0;
    for (let s = 0; s < S; s++) {
      let v = 0;
      const nf = L.f[s];
      if (nf >= 0) v += qf * B[rN + nf];
      const ne = L.e[s];
      if (ne >= 0) v += qe * B[rN + ne];
      B[rB + s] = v;
      if (v > mx) mx = v;
    }
    if (!mx) return false;
    const iv = 1 / mx;
    for (let s = 0; s < S; s++) B[rB + s] *= iv;
  }
  for (let i = 0; i < n; i++) {
    const rC = i * S, rN = (i + 1) * S;
    let pf = 0, pe = 0;
    for (let s = 0; s < S; s++) {
      const cv = F[rC + s];
      if (!cv) continue;
      const nf = L.f[s];
      if (nf >= 0) pf += cv * B[rN + nf];
      const ne = L.e[s];
      if (ne >= 0) pe += cv * B[rN + ne];
    }
    out[i] = pf + pe > 0 ? pf / (pf + pe) : 0.5;
  }
  return true;
}

function sat(L, g, base, st) {
  let s = 0;
  for (let i = 0; i < L.n; i++) {
    s = g[base + i * st] === 1 ? L.f[s] : L.e[s];
    if (s < 0) return false;
  }
  return L.a[s] === 1;
}
const gsat = (P, g) => {
  for (let r = 0; r < P.H; r++) if (!sat(P.rows[r], g, r * P.W, 1)) return false;
  for (let c = 0; c < P.W; c++) if (!sat(P.cols[c], g, c, P.W)) return false;
  return true;
};

function bp(P, init) {
  const { W, H } = P, N = W * H;
  const mR = new Float64Array(N).fill(0.5), mC = new Float64Array(N).fill(0.5), h = new Float64Array(N);
  if (init) for (let i = 0; i < N; i++) {
    const p = Math.min(0.95, Math.max(0.05, init[i]));
    const o = (p / (1 - p)) * Math.exp((rnd() - 0.5) * 1.2);
    mR[i] = mC[i] = Math.min(0.99, Math.max(0.01, o / (1 + o)));
  }
  const wh = (m, i) => {
    if (!h[i]) return m;
    const o = (m / (1 - m)) * Math.exp(h[i]);
    return o / (1 + o);
  };
  const qL = new Float64Array(Math.max(W, H)), oL = new Float64Array(Math.max(W, H));
  for (let sw = 0; sw < 240; sw++) {
    let md = 0;
    for (let r = 0; r < H; r++) {
      const base = r * W;
      for (let c = 0; c < W; c++) qL[c] = wh(mC[base + c], base + c);
      if (!lm(P.rows[r], qL, oL)) return null;
      for (let c = 0; c < W; c++) {
        const i = base + c, nv = 0.5 * mR[i] + 0.5 * oL[c], d = Math.abs(nv - mR[i]);
        if (d > md) md = d;
        mR[i] = Math.min(0.999, Math.max(0.001, nv));
      }
    }
    for (let c = 0; c < W; c++) {
      for (let r = 0; r < H; r++) qL[r] = wh(mR[r * W + c], r * W + c);
      if (!lm(P.cols[c], qL, oL)) return null;
      for (let r = 0; r < H; r++) {
        const i = r * W + c, nv = 0.5 * mC[i] + 0.5 * oL[r], d = Math.abs(nv - mC[i]);
        if (d > md) md = d;
        mC[i] = Math.min(0.999, Math.max(0.001, nv));
      }
    }
    if (sw >= 30) {
      const gm = Math.min(0.25, 0.02 + (sw - 30) * 0.004);
      for (let i = 0; i < N; i++) {
        const a = wh(mR[i], i), b = wh(mC[i], i), o = (a / (1 - a)) * (b / (1 - b)), bel = o / (1 + o);
        h[i] = Math.max(-12, Math.min(12, h[i] + gm * (2 * bel - 1)));
      }
      if (md < 0.0005) break;
    }
  }
  const bel = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    const a = wh(mR[i], i), b = wh(mC[i], i), o = (a / (1 - a)) * (b / (1 - b));
    bel[i] = o / (1 + o);
  }
  return bel;
}

function solve(P) {
  const { W, H } = P, N = W * H;
  if (N < 1500) {
    nd = 0; cap = 3000000; pref = null;
    try {
      const g = new Uint8Array(N);
      if (prop(P, g, allL(P))) return dfs(P, g, []);
    } catch { }
    return null;
  }
  let lastBel = null;
  const tierCap = [150000, 150000, 250000, 400000];
  for (let att = 0; att < 3; att++) {
    const bel = bp(P, att === 0 ? undefined : lastBel);
    if (!bel) continue;
    lastBel = bel;
    const ro = new Uint8Array(N);
    for (let i = 0; i < N; i++) ro[i] = bel[i] >= 0.5 ? 1 : 2;
    if (gsat(P, ro)) return ro;
    const bR = new Uint8Array(H), bC = new Uint8Array(W);
    for (let r = 0; r < H; r++) if (!sat(P.rows[r], ro, r * W, 1)) bR[r] = 1;
    for (let c = 0; c < W; c++) if (!sat(P.cols[c], ro, c, W)) bC[c] = 1;
    const tiers = [0.45, 0.25, 0.10, -1];
    for (let ti = 0; ti < 4; ti++) {
      const tier = tiers[ti], g = new Uint8Array(N);
      for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) {
        const i = r * W + c;
        g[i] = tier < 0 || bR[r] || bC[c] || Math.abs(bel[i] - 0.5) <= tier ? 0 : ro[i];
      }
      nd = 0; cap = tierCap[ti]; pref = ro;
      try {
        if (prop(P, g, allL(P))) {
          const res = dfs(P, g, []);
          if (res && gsat(P, res)) { pref = null; return res; }
        }
      } catch { }
      pref = null;
    }
  }
  return null;
}

function parse(text) {
  const ls = text.split('\n').map(s => s.trim());
  const [W, H] = ls[0].split(/\s+/).map(Number);
  const cl = s => s ? s.split(/\s+/).map(Number).filter(x => x > 0) : [];
  const rc = [], cc = [];
  for (let r = 0; r < H; r++) rc.push(cl(ls[1 + r]));
  for (let c = 0; c < W; c++) cc.push(cl(ls[1 + H + c]));
  return { W, H, rc, cc };
}

function main() {
  const ids = rds(I).sort();
  const ps = ids.map(id => {
    const { W, H, rc, cc } = parse(rdf(join(I, id, 'puzzle.txt'), 'utf8'));
    return { id, W, H, rows: rc.map(b => mk(b, W)), cols: cc.map(b => mk(b, H)) };
  });
  ps.sort((x, y) => x.W * x.H - y.W * y.H);
  for (const P of ps) {
    const g = solve(P) ?? new Uint8Array(P.W * P.H).fill(2);
    const out = [];
    for (let r = 0; r < P.H; r++) {
      let line = '';
      for (let c = 0; c < P.W; c++) line += g[r * P.W + c] === 1 ? '#' : '.';
      out.push(line);
    }
    mkd(join(O, P.id), { recursive: true });
    wrf(join(O, P.id, 'solution.txt'), out.join('\n') + '\n');
  }
}
main();
