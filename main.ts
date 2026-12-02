// Nonogram solver (rebuilt 2026-12-03): exact line solving by dynamic
// programming over block placements, iterated to a fixed point with a dirty
// queue; probing to a fixed point (every unknown cell tried both ways at the
// root, the most constrained line's cells deeper in the search — a value that
// contradicts is ruled out, and deductions both trials agree on are kept);
// then depth-first search branching on the first unknown cell of the most
// constrained line, FILLED first.
//
// Line-solve results are cached per puzzle (the same line content recurs
// across sibling search nodes), which roughly doubles the search speed.
//
// Determinism: every budget is counted in work (line solves), never in
// wall-clock time, and nothing reads the clock or the environment, so two
// runs on the same input write the same bytes. On budget exhaustion the
// most-determined consistent grid seen is written with its remaining
// unknown cells empty (a valid-format answer).
//
// I/O (per the kit): MAKEFUN_INPUT_DIR/<id>/puzzle.txt holds "<width>
// <height>", then the row clues top to bottom, then the column clues left
// to right, an empty line's clue written "0". The answer
// MAKEFUN_OUTPUT_DIR/<id>/solution.txt is one line per row of '#'
// (filled) and '.' (empty).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;

// ---- line solver (flat DP) ----
let _cap = 0, _fwd, _bwd, _eP, _fP, _fillD, _canE;
function ensureScratch(n) {
  if (n <= _cap) return;
  _cap = Math.max(n, _cap * 2);
  _fwd = new Uint8Array(_cap); _bwd = new Uint8Array(_cap);
  _eP = new Int32Array(_cap); _fP = new Int32Array(_cap);
  _fillD = new Int32Array(_cap); _canE = new Uint8Array(_cap);
}
// returns -1 contradiction, else #changed; writes result into out
function solveLineRaw(line, clue, out) {
  const L = line.length, k = clue.length, W = L + 1;
  ensureScratch((k + 2) * (L + 2) + 4 * (L + 2));
  const fwd = _fwd, bwd = _bwd, eP = _eP, fP = _fP;
  for (let i = 0; i < L; i++) {
    eP[i + 1] = eP[i] + (line[i] === EMPTY ? 1 : 0);
    fP[i + 1] = fP[i] + (line[i] === FILLED ? 1 : 0);
  }
  for (let i = 0; i <= L; i++) fwd[i] = fP[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], row = j * W, prev = (j - 1) * W;
    fwd[row] = 0;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[row + i - 1] && line[i - 1] !== FILLED ? 1 : 0;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && eP[i] - eP[s] === 0) {
          if (j === 1) ok = fwd[s];
          else if (s >= 1 && line[s - 1] !== FILLED) ok = fwd[prev + s - 1];
        }
      }
      fwd[row + i] = ok;
    }
  }
  if (!fwd[k * W + L]) return -1;
  for (let i = 0; i <= L; i++) bwd[k * W + i] = fP[L] - fP[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], row = j * W, next = (j + 1) * W;
    bwd[row + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[row + i + 1] ? 1 : 0;
      if (!ok) {
        const e = i + len;
        if (e <= L && eP[e] - eP[i] === 0) {
          if (j === k - 1) ok = bwd[k * W + e];
          else if (e < L && line[e] !== FILLED) ok = bwd[next + e + 1];
        }
      }
      bwd[row + i] = ok;
    }
  }
  const fillD = _fillD, canE = _canE;
  for (let c = 0; c <= L; c++) fillD[c] = 0;
  for (let c = 0; c < L; c++) {
    canE[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) if (fwd[j * W + c] && bwd[j * W + c + 1]) { canE[c] = 1; break; }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (eP[s + len] - eP[s] !== 0) continue;
      const leftOk = j === 0 ? fwd[s] : (s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1]);
      if (!leftOk) continue;
      const e = s + len;
      const rightOk = j === k - 1 ? bwd[k * W + e] : (e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1]);
      if (!rightOk) continue;
      fillD[s]++; fillD[e]--;
    }
  }
  let cover = 0, changed = 0;
  for (let c = 0; c < L; c++) {
    cover += fillD[c];
    const canF = cover > 0, canEm = canE[c] === 1, cur = line[c];
    if (cur === FILLED) { if (!canF) return -1; out[c] = FILLED; }
    else if (cur === EMPTY) { if (!canEm) return -1; out[c] = EMPTY; }
    else if (canF && canEm) out[c] = UNKNOWN;
    else if (canF) out[c] = FILLED;
    else if (canEm) out[c] = EMPTY;
    else return -1;
    if (out[c] !== cur) changed++;
  }
  return changed;
}

// cache: key = lineId + line bytes; value = Int8Array result or -1
const lineCache = new Map();
const CACHE_CAP = 300000;
function solveLineCached(line, clue, lineId, out) {
  let key = lineId + ':';
  for (let i = 0; i < line.length; i++) key += line[i];
  const hit = lineCache.get(key);
  if (hit !== undefined) {
    if (hit === -1) return -1;
    out.set(hit);
    let ch = 0; for (let i = 0; i < line.length; i++) if (hit[i] !== line[i]) ch++;
    return ch;
  }
  const r = solveLineRaw(line, clue, out);
  if (lineCache.size < CACHE_CAP) lineCache.set(key, r === -1 ? -1 : Int8Array.from(out.subarray(0, line.length)));
  return r;
}

// ---- puzzle ----
function solvePuzzle(p, budget, variant) {
  lineCache.clear();
  const W = p.width, H = p.height;
  const state = { work: 0, budget, nodes: 0, variant: variant ?? 0 };
  let best = null, bestUnknown = Infinity;
  const rowBuf = new Int8Array(Math.max(W, H));
  const outBuf = new Int8Array(Math.max(W, H));

  function propagate(grid, inR, inC) {
    while (true) {
      let progressed = false;
      for (let y = 0; y < H; y++) {
        if (!inR[y]) continue;
        inR[y] = 0; progressed = true;
        for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
        if (++state.work > state.budget) return 'over';
        const n = solveLineCached(rowBuf.subarray(0, W), p.rows[y], 'r' + y, outBuf);
        if (n < 0) return 'contradiction';
        if (n > 0) for (let x = 0; x < W; x++) if (outBuf[x] !== rowBuf[x]) { grid[y * W + x] = outBuf[x]; inC[x] = 1; }
      }
      for (let x = 0; x < W; x++) {
        if (!inC[x]) continue;
        inC[x] = 0; progressed = true;
        for (let y = 0; y < H; y++) rowBuf[y] = grid[y * W + x];
        if (++state.work > state.budget) return 'over';
        const n = solveLineCached(rowBuf.subarray(0, H), p.cols[x], 'c' + x, outBuf);
        if (n < 0) return 'contradiction';
        if (n > 0) for (let y = 0; y < H; y++) if (outBuf[y] !== rowBuf[y]) { grid[y * W + x] = outBuf[y]; inR[y] = 1; }
      }
      if (!progressed) return 'ok';
    }
  }

  function countUnknown(grid) { let n = 0; for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++; return n; }
  function verify(grid) {
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    const clueOf = (cells) => { const o = []; let r = 0; for (let i = 0; i < cells.length; i++) { if (cells[i] === FILLED) r++; else if (r) { o.push(r); r = 0; } } if (r) o.push(r); return o; };
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
    for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) col[y] = grid[y * W + x]; if (!same(clueOf(col), p.cols[x])) return false; }
    return true;
  }

  // most constrained line: returns {cells:[indices], isRow, idx, u}
  function mostConstrainedLine(grid) {
    let bestU = Infinity, bestCells = null;
    for (let y = 0; y < H; y++) {
      const cells = [];
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) cells.push(y * W + x);
      if (cells.length > 0 && cells.length < bestU) { bestU = cells.length; bestCells = cells; }
    }
    for (let x = 0; x < W; x++) {
      const cells = [];
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) cells.push(y * W + x);
      if (cells.length > 0 && cells.length < bestU) { bestU = cells.length; bestCells = cells; }
    }
    return bestCells;
  }

  function trialPropagate(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const inR = new Uint8Array(H), inC = new Uint8Array(W);
    inR[(cell / W) | 0] = 1; inC[cell % W] = 1;
    const st = propagate(g, inR, inC);
    return { g, st };
  }

  // probe the given cells (bounded count): rule out contradicting values,
  // adopt the surviving trial's grid, and merge deductions both agree on
  function probeLine(grid, cells, maxProbe) {
    let changedAny = false;
    const n = Math.min(cells.length, maxProbe);
    for (let i = 0; i < n; i++) {
      const cell = cells[i];
      if (grid[cell] !== UNKNOWN) continue;
      const a = trialPropagate(grid, cell, FILLED);
      if (a.st === 'over') return 'over';
      const b = trialPropagate(grid, cell, EMPTY);
      if (b.st === 'over') return 'over';
      if (a.st === 'contradiction' && b.st === 'contradiction') return 'contradiction';
      if (a.st === 'ok' && countUnknown(a.g) === 0) { grid.set(a.g); return 'done'; }
      if (b.st === 'ok' && countUnknown(b.g) === 0) { grid.set(b.g); return 'done'; }
      if (a.st === 'contradiction') { grid.set(b.g); changedAny = true; }
      else if (b.st === 'contradiction') { grid.set(a.g); changedAny = true; }
      else {
        // Both values survive: keep whatever both propagations agree on.
        let merged = false;
        for (let j = 0; j < grid.length; j++) if (grid[j] === UNKNOWN && a.g[j] !== UNKNOWN && a.g[j] === b.g[j]) { grid[j] = a.g[j]; merged = true; }
        if (merged) {
          const inR = new Uint8Array(H).fill(1), inC = new Uint8Array(W).fill(1);
          const st = propagate(grid, inR, inC);
          if (st !== 'ok') return st;
          changedAny = true;
        }
      }
      if (countUnknown(grid) === 0) return 'done';
      if (state.work > state.budget) return 'over';
    }
    return changedAny ? 'changed' : 'none';
  }

  function visit(grid, seedR, seedC, depth) {
    if (state.work > state.budget) return null;
    state.nodes++;
    const inR = new Uint8Array(H), inC = new Uint8Array(W);
    if (seedR < 0) { inR.fill(1); inC.fill(1); } else { inR[seedR] = 1; inC[seedC] = 1; }
    let status = propagate(grid, inR, inC);
    if (status !== 'ok') return null;
    let u = countUnknown(grid);
    if (u === 0) return verify(grid) ? grid : null;
    if (u < bestUnknown) { bestUnknown = u; best = grid.slice(); }
    // probing to a fixpoint: full at root, most-constrained line deeper
    for (let round = 0; round < 60; round++) {
      let cells;
      if (depth === 0) {
        cells = [];
        for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cells.push(i);
      } else if (u <= 2600) {
        cells = mostConstrainedLine(grid);
        if (!cells) break;
      } else break;
      const pr = probeLine(grid, cells, cells.length);
      if (pr === 'over' || pr === 'contradiction') return null;
      if (pr === 'done') return verify(grid) ? grid : null;
      if (pr !== 'changed') break;
      if (state.work > state.budget) return null;
      u = countUnknown(grid);
      if (u === 0) return verify(grid) ? grid : null;
      if (u < bestUnknown) { bestUnknown = u; best = grid.slice(); }
    }
    u = countUnknown(grid);
    if (u === 0) return verify(grid) ? grid : null;
    if (u < bestUnknown) { bestUnknown = u; best = grid.slice(); }
    if (state.work > state.budget) return null;
    const cells = mostConstrainedLine(grid);
    if (!cells) return null;
    const cell = state.variant === 1 ? cells[cells.length - 1] : cells[0];
    const cx = cell % W, cy = (cell / W) | 0;
    for (const v of [FILLED, EMPTY]) {
      const child = grid.slice();
      child[cell] = v;
      const found = visit(child, cy, cx, depth + 1);
      if (found) return found;
      if (state.work > state.budget) return null;
    }
    return null;
  }

  const solved = visit(new Int8Array(W * H), -1, -1, 0);
  if (solved) return { grid: solved, solved: true };
  if (best) { for (let i = 0; i < best.length; i++) if (best[i] === UNKNOWN) best[i] = EMPTY; return { grid: best, solved: false }; }
  return { grid: new Int8Array(W * H).fill(EMPTY), solved: false };
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return { width, height, rows: lines.slice(1, 1 + height).map(clue), cols: lines.slice(1 + height, 1 + height + width).map(clue) };
}
function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) { let r = ''; for (let x = 0; x < p.width; x++) r += grid[y * p.width + x] === FILLED ? '#' : '.'; out.push(r); }
  return out.join('\n') + '\n';
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const area = puzzle.width * puzzle.height;
  let grid;
  if (area <= 900) {
    grid = solvePuzzle(puzzle, 100000, 0).grid;
  } else if (area <= 2600) {
    grid = solvePuzzle(puzzle, 300000, 0).grid;
  } else {
    grid = solvePuzzle(puzzle, 800000, 0).grid;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
