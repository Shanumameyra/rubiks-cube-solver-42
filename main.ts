// Rubik's Cube solver — Herbert Kociemba's two-phase algorithm, implemented from
// scratch in this file (no dependencies, no network, no clock, no randomness).
// One run answers every cube in the input directory: it reads
//   <input>/<id>/cube.txt   (54-letter facelet string, Kociemba order U R F D L B)
// and writes
//   <output>/<id>/solution.txt   (moves separated by spaces, half-turn metric)
//
// Design (my own code throughout):
//   * Cubie model cp/co/ep/eo with the six quarter turns; the other 12 moves are
//     built by repeating a quarter turn. The tables below are the standard cube
//     geometry (a face turn cycles four corners and four edges); I verified them
//     against the kit checker's move table before trusting them.
//   * Phase 1 reaches the subgroup G1 = <U,D,R2,F2,L2,B2> using the coordinates
//     twist (3^7), flip (2^11) and slice (C(12,4)); pruning tables sliceFlip and
//     sliceTwist are built by breadth-first search at startup.
//   * Phase 2 solves inside G1 using corner permutation (8!), the permutation
//     of the eight U/D edges (8!) and the permutation of the four slice edges
//     (4!); pruning tables are parity-split: cornParity[cornerPerm][edgeParity]
//     and edgeParity[edgePerm][cornerParity], plus a slice-permutation depth
//     table, all built by breadth-first search over the ten G1 moves.
//   * Search is iterative-deepening depth-first search with a fixed NODE budget
//     per cube, never the wall clock, so two runs write identical bytes.
//     Up to 150 phase-1 solutions per depth are collected, ranked by their
//     total lower bound (phase-1 length + phase-2 bound), and each is solved
//     in phase 2 (iterative deepening from the bound, capped per call); the
//     shortest complete solution wins. That is what beats a solver that stops
//     at its first solution of at most 22 moves.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const FACE_OF = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };
// Opposite face of each face (U<->D, R<->L, F<->B).
const OPPOSITE = [3, 4, 5, 0, 1, 2];
// The ten moves of the phase-2 subgroup G1: U,U2,U',D,D2,D',R2,F2,L2,B2.
// A move number is face*3 + power, power 0 = quarter, 1 = half, 2 = counter-quarter.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

// The six quarter turns as cubie permutations and orientation deltas.
// cp[to] = corner that moves to position `to`; applying a turn replaces
// corner `to` with the corner that was at cp[to], adding co[to] to its twist.
// Same for edges. Corners are URF UFL ULB UBR DFR DLF DBL DRB (0..7);
// edges are UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// A cube in cubie form. cp/co have 8 entries (corners), ep/eo 12 (edges).
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
           ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Multiply cube c by a basic turn b (in place): c := c * b.
function multiplyBasic(c, b) {
  const cp = new Array(8); const co = new Array(8);
  for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + b.co[to]) % 3; }
  const ep = new Array(12); const eo = new Array(12);
  for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + b.eo[to]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}
// The 18 move cubies (face*3+power), each a quarter turn repeated power+1 times.
const MOVE_CUBIES = [];
for (let face = 0; face < 6; face++) {
  for (let power = 0; power < 3; power++) {
    const c = solvedCube();
    for (let k = 0; k <= power; k++) multiplyBasic(c, BASIC[face]);
    MOVE_CUBIES.push(c);
  }
}
// Apply move number m to cube c (in place).
function applyMoveNumber(c, m) {
  const mc = MOVE_CUBIES[m];
  const cp = new Array(8); const co = new Array(8);
  for (let to = 0; to < 8; to++) { const from = mc.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + mc.co[to]) % 3; }
  const ep = new Array(12); const eo = new Array(12);
  for (let to = 0; to < 12; to++) { const from = mc.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + mc.eo[to]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const parseMove = (tok) => {
  const mm = /^([URFDLB])([2']?)$/.exec(tok);
  if (mm === null) return -1;
  return FACE_OF[mm[1]] * 3 + (mm[2] === '' ? 0 : mm[2] === '2' ? 1 : 2);
};

// ---- Facelet string <-> cubie form (Kociemba order: faces U R F D L B) ----
// Facelet indices of each corner position, in the order [U/D facelet, ...]
// (corner colours are listed in that same cyclic order below).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ---- Coordinates ----
// Binomial coefficients C[n][k] for n <= 12.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

// Corner twist: base-3 number of co[0..6]. Range 0..2186.
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function coFromTwist(t, co) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
// Edge flip: base-2 number of eo[0..10]. Range 0..2047.
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function eoFromFlip(f, eo) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum % 2;
}
// Slice: index of the set of positions holding the four middle-slice edges
// (FR FL BL BR, edge numbers 8..11) among the 12 edge positions. Range 0..494.
// The solved cube has slice edges at positions 8,9,10,11, i.e. index 494.
function sliceOf(ep) {
  let idx = 0; let k = 4;
  for (let i = 11; i >= 0; i--) if (ep[i] >= 8) { idx += CNK[i][k]; k--; }
  return idx;
}
function epFromSlice(s, ep) {
  const chosen = [];
  let k = 4; let rem = s;
  for (let i = 11; i >= 0; i--) {
    if (k === 0) break;
    if (CNK[i][k] <= rem) { chosen.push(i); rem -= CNK[i][k]; k--; }
  }
  // chosen is descending; slice edges 8..11 go to the chosen positions in
  // ascending order, the other edges 0..7 fill the rest ascending.
  const isSlicePos = new Array(12).fill(false);
  for (const p of chosen) isSlicePos[p] = true;
  let si = 0; let oi = 0;
  for (let i = 0; i < 12; i++) ep[i] = isSlicePos[i] ? 8 + si++ : oi++;
}
// Corner permutation: Lehmer code of cp. Range 0..40319.
function cornPermOf(cp) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let cnt = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) cnt++;
    idx = idx * (8 - i) + cnt;
  }
  return idx;
}
function cpFromPerm(idx, cp) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    cp[i] = avail.splice(d, 1)[0];
  }
}
// Permutation of the eight U/D edges (edge numbers 0..7) in positions 0..7.
// Range 0..40319. (In phase 2 the slice edges stay in positions 8..11.)
function edgePermUDOf(ep) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let cnt = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) cnt++;
    idx = idx * (8 - i) + cnt;
  }
  return idx;
}
function epUDFromPerm(idx, ep8) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    ep8[i] = avail.splice(d, 1)[0];
  }
}
// Permutation of the four middle-slice edges (numbers 8..11) in positions
// 8..11, as a Lehmer index. Range 0..23. Only meaningful inside G1, where
// the slice edges stay in the slice; phase 2 must solve this too, because
// corner and U/D-edge permutations being solved does NOT imply it (e.g. the
// commutator R2 F2 R2 F2 cycles three slice edges while leaving the rest).
function slicePermOf(ep) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let cnt = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) cnt++;
    idx = idx * (4 - i) + cnt;
  }
  return idx;
}
function slicePermFromIndex(idx, sp4) {
  const avail = [8, 9, 10, 11];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    sp4[i] = avail.splice(d, 1)[0];
  }
}
// Parity (0 even, 1 odd) of a permutation given as an array of distinct values.
function parityOf(arr) {
  let inv = 0;
  for (let i = 0; i < arr.length; i++)
    for (let j = i + 1; j < arr.length; j++) if (arr[j] < arr[i]) inv++;
  return inv & 1;
}

// ---- Coordinate move tables (built at startup from the cubie model) ----
// Each table maps (coordinate, move) -> coordinate after the move.
const NTWIST = 2187; const NFLIP = 2048; const NSLICE = 495; const NPERM = 40320;
let twistMove, flipMove, sliceMove, cornMove, edgeMove, slicePermMoveG1;
// Parity change each move causes on the corner permutation and on the full
// 12-edge permutation (0 even, 1 odd). For every move the two agree, since a
// face turn is a 4-cycle (odd) or a double 2-cycle (even) on both.
const cornerParityMove = new Array(18);
const fullEdgeParityMove = new Array(18);

function buildMoveTables() {
  twistMove = new Uint16Array(NTWIST * 18);
  flipMove = new Uint16Array(NFLIP * 18);
  sliceMove = new Uint16Array(NSLICE * 18);
  cornMove = new Uint16Array(NPERM * 18);
  edgeMove = new Uint16Array(NPERM * 18);
  const c = solvedCube();
  const co = new Array(8); const eo = new Array(12); const ep = new Array(12);
  const cp = new Array(8); const ep8 = new Array(8);
  // Twist table: vary the corner orientations, everything else solved.
  for (let t = 0; t < NTWIST; t++) {
    coFromTwist(t, co);
    c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = co.slice();
    c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMoveNumber(d, m);
      twistMove[t * 18 + m] = twistOf(d.co);
    }
  }
  // Flip table: vary the edge orientations, everything else solved.
  for (let f = 0; f < NFLIP; f++) {
    eoFromFlip(f, eo);
    c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
    c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; c.eo = eo.slice();
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMoveNumber(d, m);
      flipMove[f * 18 + m] = flipOf(d.eo);
    }
  }
  // Slice table: vary which positions hold the slice edges, rest solved.
  for (let s = 0; s < NSLICE; s++) {
    epFromSlice(s, ep);
    c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
    c.ep = ep.slice(); c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMoveNumber(d, m);
      sliceMove[s * 18 + m] = sliceOf(d.ep);
    }
  }
  // Corner-permutation table: vary the corner permutation, rest solved.
  for (let p = 0; p < NPERM; p++) {
    cpFromPerm(p, cp);
    c.cp = cp.slice(); c.co = [0, 0, 0, 0, 0, 0, 0, 0];
    c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMoveNumber(d, m);
      cornMove[p * 18 + m] = cornPermOf(d.cp);
    }
  }
  // UD-edge-permutation table: vary the permutation of edges 0..7, rest solved.
  for (let p = 0; p < NPERM; p++) {
    epUDFromPerm(p, ep8);
    c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
    c.ep = [ep8[0], ep8[1], ep8[2], ep8[3], ep8[4], ep8[5], ep8[6], ep8[7], 8, 9, 10, 11];
    c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMoveNumber(d, m);
      edgeMove[p * 18 + m] = edgePermUDOf(d.ep);
    }
  }
  // Slice-permutation table, G1 moves only: slicePermMoveG1[sp*10+gi].
  slicePermMoveG1 = new Uint8Array(24 * 10);
  const sp4 = new Array(4);
  for (let p = 0; p < 24; p++) {
    slicePermFromIndex(p, sp4);
    c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
    c.ep = [0, 1, 2, 3, 4, 5, 6, 7, sp4[0], sp4[1], sp4[2], sp4[3]];
    c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let gi = 0; gi < 10; gi++) {
      const d = cloneCube(c);
      applyMoveNumber(d, G1_MOVES[gi]);
      slicePermMoveG1[p * 10 + gi] = slicePermOf(d.ep);
    }
  }
  // Parity each move induces on corner and on full edge permutations.
  for (let m = 0; m < 18; m++) {
    cornerParityMove[m] = parityOf(MOVE_CUBIES[m].cp);
    fullEdgeParityMove[m] = parityOf(MOVE_CUBIES[m].ep);
  }
}

// ---- Pruning tables (breadth-first search at startup) ----
// sliceFlip[s*2048+f] / sliceTwist[s*2187+t]: min moves to reach G1 from
// (slice, flip) / (slice, twist). Solved slice index is 494 (see sliceOf).
const SOLVED_SLICE = 494;
let sliceFlip, sliceTwist, cornParity, edgeParity, sliceDepth;

function bfsFill(table, start, next) {
  table.fill(-1);
  const queue = new Int32Array(table.length);
  let head = 0; let tail = 0;
  table[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const d = table[cur] + 1;
    for (const nxt of next(cur)) {
      if (table[nxt] === -1) { table[nxt] = d; queue[tail++] = nxt; }
    }
  }
  return tail; // number of states reached
}

function buildPruneTables() {
  sliceFlip = new Int8Array(NSLICE * NFLIP);
  sliceTwist = new Int8Array(NSLICE * NTWIST);
  bfsFill(sliceFlip, SOLVED_SLICE * NFLIP + 0, (cur) => {
    const s = (cur / NFLIP) | 0; const f = cur % NFLIP;
    const out = new Array(18);
    for (let m = 0; m < 18; m++) out[m] = sliceMove[s * 18 + m] * NFLIP + flipMove[f * 18 + m];
    return out;
  });
  bfsFill(sliceTwist, SOLVED_SLICE * NTWIST + 0, (cur) => {
    const s = (cur / NTWIST) | 0; const t = cur % NTWIST;
    const out = new Array(18);
    for (let m = 0; m < 18; m++) out[m] = sliceMove[s * 18 + m] * NTWIST + twistMove[t * 18 + m];
    return out;
  });
  // Phase-2 tables: cornParity[cp*2 + edgeParity] and
  // edgeParity[ep*2 + cornerParity], BFS over the ten G1 moves. The parity
  // tracked is that of the FULL 12-edge permutation (a solution ends at the
  // solved cube, so its edge parity is 0; the table is the distance to
  // (0,0) in (perm, parity) space, a valid lower bound).
  cornParity = new Int8Array(NPERM * 2);
  edgeParity = new Int8Array(NPERM * 2);
  bfsFill(cornParity, 0, (cur) => {
    const cp = cur >> 1; const epar = cur & 1;
    const out = [];
    for (const m of G1_MOVES) out.push(cornMove[cp * 18 + m] * 2 + (epar ^ fullEdgeParityMove[m]));
    return out;
  });
  bfsFill(edgeParity, 0, (cur) => {
    const ep = cur >> 1; const cpar = cur & 1;
    const out = [];
    for (const m of G1_MOVES) out.push(edgeMove[ep * 18 + m] * 2 + (cpar ^ cornerParityMove[m]));
    return out;
  });
  // Slice-permutation depth: min G1 moves to sort the four slice edges.
  sliceDepth = new Int8Array(24);
  bfsFill(sliceDepth, 0, (cur) => {
    const out = [];
    for (let gi = 0; gi < 10; gi++) out.push(slicePermMoveG1[cur * 10 + gi]);
    return out;
  });
}

// Lower bounds used by the searches. A table entry of -1 (unreachable pair)
// is treated as 0; real cube states always hit a filled entry.
function prune1(t, f, s) {
  const a = sliceFlip[s * NFLIP + f];
  const b = sliceTwist[s * NTWIST + t];
  return Math.max(a < 0 ? 0 : a, b < 0 ? 0 : b);
}
function prune2(cp, ep, sp, cpar, epar) {
  const a = cornParity[cp * 2 + epar];
  const b = edgeParity[ep * 2 + cpar];
  const c = sliceDepth[sp];
  return Math.max(a < 0 ? 0 : a, b < 0 ? 0 : b, c < 0 ? 0 : c);
}

// ---- Search ----
// A shared node budget per cube. Counting nodes (never the clock) keeps the
// search deterministic: the same input always yields the same output bytes.
// `limit` bounds a whole cube; `callLimit` bounds one phase-2 call, so a
// single pathological phase-1 state cannot eat the cube's budget.
const budget = { nodes: 0, limit: 25000000, aborted: false, callNodes: 0, callLimit: 0, callAborted: false };
function tick() {
  budget.nodes++;
  budget.callNodes++;
  if (budget.nodes > budget.limit) budget.aborted = true;
  if (budget.callLimit > 0 && budget.callNodes > budget.callLimit) budget.callAborted = true;
  return !budget.aborted && !budget.callAborted;
}

// Phase 1: depth-first search from (t, f, s) for solutions of exactly
// `depth` moves that reach G1. Found solutions are handed to onSolution in
// deterministic move order; the search stops early once `cap` solutions
// were collected or the node budget runs out.
function dfs1(t, f, s, depth, prevFace, path, cap, found, onSolution) {
  if (!tick()) return;
  if (prune1(t, f, s) > depth) return;
  if (depth === 0) {
    if (t === 0 && f === 0 && s === SOLVED_SLICE) { found.count++; onSolution(path.slice()); }
    return;
  }
  for (let m = 0; m < 18; m++) {
    if (budget.aborted || found.count >= cap) return;
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    // Opposite faces commute: only allow the higher-numbered face second,
    // so U D and D U are not both searched.
    if (prevFace >= 0 && OPPOSITE[face] === prevFace && face < prevFace) continue;
    path.push(m);
    dfs1(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[s * 18 + m],
      depth - 1, face, path, cap, found, onSolution);
    path.pop();
  }
}

// Phase 2: depth-first search inside G1 from (cp, ep, sp, cpar, epar),
// at most maxLen moves deep. Returns true when the path holds a solution.
function dfs2(cp, ep, sp, cpar, epar, depth, prevFace, path) {
  if (!tick()) return false;
  if (prune2(cp, ep, sp, cpar, epar) > depth) return false;
  if (depth === 0) return cp === 0 && ep === 0 && sp === 0;
  for (let gi = 0; gi < G1_MOVES.length; gi++) {
    const m = G1_MOVES[gi];
    if (budget.aborted || budget.callAborted) return false;
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && OPPOSITE[face] === prevFace && face < prevFace) continue;
    path.push(m);
    if (dfs2(cornMove[cp * 18 + m], edgeMove[ep * 18 + m], slicePermMoveG1[sp * 10 + gi],
        cpar ^ cornerParityMove[m], epar ^ fullEdgeParityMove[m],
        depth - 1, face, path)) return true;
    path.pop();
  }
  return false;
}

function solvePhase2(cp, ep, sp, cpar, epar, maxLen, callLimit) {
  // Iterative deepening from the pruning bound: returns the SHORTEST
  // phase-2 solution within maxLen, or null when the call's node cap runs
  // out. (A single DFS at maxLen was tried: it returns long solutions and
  // ratchets unreliably, scoring below this on the practice set.)
  budget.callNodes = 0;
  budget.callAborted = false;
  budget.callLimit = callLimit;
  const lo = prune2(cp, ep, sp, cpar, epar);
  let found = null;
  for (let d = lo; d <= maxLen; d++) {
    const path = [];
    if (dfs2(cp, ep, sp, cpar, epar, d, -1, path)) { found = path; break; }
    if (budget.aborted || budget.callAborted) break;
  }
  budget.callLimit = 0;
  budget.callAborted = false;
  return found;
}

// Merge consecutive moves on the same face (U U -> U2, U U' -> nothing).
// Used once at the end, where a phase-1 tail and a phase-2 head can share a face.
function normalize(moves) {
  const stack = [];
  for (const m of moves) {
    const face = (m / 3) | 0;
    const power = (m % 3) + 1;
    const top = stack[stack.length - 1];
    if (top !== undefined && top.face === face) {
      const p = (top.power + power) % 4;
      stack.pop();
      if (p !== 0) stack.push({ face, power: p });
    } else {
      stack.push({ face, power });
    }
  }
  return stack.map((e) => e.face * 3 + (e.power - 1));
}

// Solve one cube. Returns the move list, or null when the node budget ran
// out before any complete solution was found (callers then answer empty).
function solveOne(cube) {
  const t0 = twistOf(cube.co);
  const f0 = flipOf(cube.eo);
  const s0 = sliceOf(cube.ep);
  budget.nodes = 0;
  budget.aborted = false;
  budget.callLimit = 0;
  budget.callAborted = false;
  let best = null;
  const h0 = prune1(t0, f0, s0);
  // Phase-1 depth never needs to pass 12, and never needs to reach the
  // length of the best complete solution found so far.
  for (let d1 = h0; d1 <= 12; d1++) {
    if (budget.aborted) break;
    if (best !== null && d1 >= best.length) break;
    budget.callLimit = 0;
    budget.callAborted = false;
    const sols1 = [];
    const found = { count: 0 };
    dfs1(t0, f0, s0, d1, -1, [], 150, found, (sol) => sols1.push(sol));
    // Rank the phase-1 solutions by their total lower bound (phase-1 length
    // + phase-2 bound) so the most promising states are tried first and the
    // ratchet cuts the rest off early.
    const ranked = [];
    for (const s1 of sols1) {
      if (budget.aborted) break;
      // The phase-2 start state, read off the cube after phase 1 (the
      // slice permutation is not tracked by the phase-1 coordinates).
      const after = cloneCube(cube);
      for (const m of s1) applyMoveNumber(after, m);
      const cp = cornPermOf(after.cp);
      const ep = edgePermUDOf(after.ep);
      const sp = slicePermOf(after.ep);
      const cpar = parityOf(after.cp);
      const epar = parityOf(after.ep);
      ranked.push({ s1, cp, ep, sp, cpar, epar, lb: s1.length + prune2(cp, ep, sp, cpar, epar) });
    }
    ranked.sort((a, b) => a.lb - b.lb);
    for (const r of ranked) {
      if (budget.aborted) break;
      // First solution: any phase-2 length up to 18 (the subgroup's
      // diameter), so a hard cube still gets answered. After that, only
      // accept a strictly shorter total.
      const maxLen2 = best === null ? 18 : best.length - r.s1.length - 1;
      if (maxLen2 < 0) continue;
      if (prune2(r.cp, r.ep, r.sp, r.cpar, r.epar) > maxLen2) continue;
      const s2 = solvePhase2(r.cp, r.ep, r.sp, r.cpar, r.epar, maxLen2, 2000000);
      if (s2 !== null) {
        const total = normalize(r.s1.concat(s2));
        if (best === null || total.length < best.length) best = total;
      }
    }
  }
  return best;
}

// ---- Entry point ----
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPruneTables();
for (const id of readdirSync(INPUT_DIR).sort()) {
  let text = '';
  try { text = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim(); } catch { text = ''; }
  const cube = text === '' ? null : fromFacelets(text);
  let moves = [];
  if (cube !== null) {
    const sol = solveOne(cube);
    if (sol !== null) moves = sol;
  }
  const out = moves.map(moveName).join(' ');
  // The output mount is writable; the try/catch only guards a read-only
  // surprise so one failed write cannot kill the remaining instances.
  try {
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), out + '\n');
  } catch { /* leave this instance unanswered rather than crashing */ }
}
