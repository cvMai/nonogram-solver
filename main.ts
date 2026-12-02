// Complete nonogram solver: exact line solving (dynamic programming over block
// placements) iterated to a fixed point, probing (each unknown cell tried both
// ways; a value that contradicts is ruled out and deductions both trials agree
// on are kept), and depth-first search with nested guessing and backtracking
// when propagation stalls.
//
// Determinism: all budgets are counted in work (line solves / probed cells),
// never in wall-clock time, so two runs on the same input write the same bytes.
// On budget exhaustion the most-determined non-contradictory grid seen is
// written with its remaining unknown cells empty (a valid-format answer).
//
// I/O (per the kit): MAKEFUN_INPUT_DIR/<id>/puzzle.txt holds "<width> <height>",
// then the row clues top to bottom, then the column clues left to right, an
// empty line's clue written "0". The answer MAKEFUN_OUTPUT_DIR/<id>/solution.txt
// is one line per row of '#' (filled) and '.' (empty).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Exact line solving.
//
// solveLine(line, clue, out): consider every placement of the clue's blocks
// that is consistent with the known cells of `line`. Write into `out` the value
// every consistent placement agrees on (UNKNOWN where placements disagree).
// Returns false when no placement fits (contradiction).
//
// Feasibility is computed with two dynamic-programming sweeps:
//   fwd[j][i] — the first j blocks fit inside the prefix [0, i)
//   bwd[j][i] — blocks j..k-1 fit inside the suffix [i, L)
// A block may cover [s, e) only when it contains no known EMPTY cell, and the
// separator cell before/after it (when inside the line) is not known FILLED.
// Scratch arrays are module-level and reused (solveLine never recurses).
// ---------------------------------------------------------------------------
let scratchCap = 0;
let sEmptyPref, sFilledPref, sFwd, sBwd, sCanEmpty, sFillDiff;
function ensureScratch(L, k) {
  const need = (k + 2) * (L + 2) + 2 * (L + 2);
  if (need <= scratchCap) return;
  scratchCap = Math.max(need, scratchCap * 2);
  sEmptyPref = new Int32Array(scratchCap);
  sFilledPref = new Int32Array(scratchCap);
  sFwd = new Uint8Array(scratchCap);
  sBwd = new Uint8Array(scratchCap);
  sCanEmpty = new Uint8Array(scratchCap);
  sFillDiff = new Int32Array(scratchCap);
}

function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const emptyPref = sEmptyPref;
  const filledPref = sFilledPref;
  for (let i = 0; i < L; i++) {
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;

  const W1 = L + 1;
  const fwd = sFwd;
  fwd.fill(0, 0, (k + 1) * W1);
  sBwd.fill(0, 0, (k + 1) * (L + 2));
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      // Cell i-1 stays empty after the first j blocks.
      let ok = fwd[row + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        // Block j-1 occupies [s, i).
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          ok = j === 1
            ? fwd[s] === 1
            : s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
      }
      fwd[row + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  const bwd = sBwd;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W2;
    const next = (j + 1) * W2;
    bwd[row + L] = 0; // no blocks fit in the empty suffix [L, L); scratch is reused, so clear it
    for (let i = L - 1; i >= 0; i--) {
      // Cell i stays empty before blocks j..k-1.
      let ok = line[i] !== FILLED && bwd[row + i + 1] === 1;
      if (!ok) {
        // Block j occupies [i, e).
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          ok = j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
      }
      bwd[row + i] = ok ? 1 : 0;
    }
  }

  // canEmpty[c]: some split point j leaves cell c between blocks j-1 and j.
  // fillDiff: difference array of "some feasible placement covers cell c".
  const canEmpty = sCanEmpty;
  const fillDiff = sFillDiff;
  for (let c = 0; c <= L; c++) fillDiff[c] = 0;
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const leftOk = j === 0
        ? fwd[s] === 1
        : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!leftOk) continue;
      const e = s + len;
      const rightOk = j === k - 1
        ? bwd[k * W2 + e] === 1
        : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!rightOk) continue;
      fillDiff[s]++;
      fillDiff[e]--;
    }
  }
  let cover = 0;
  for (let c = 0; c < L; c++) {
    cover += fillDiff[c];
    const canFill = cover > 0;
    const canEmp = canEmpty[c] === 1;
    if (line[c] === FILLED) {
      if (!canFill) return false;
      out[c] = FILLED;
    } else if (line[c] === EMPTY) {
      if (!canEmp) return false;
      out[c] = EMPTY;
    } else if (canFill && canEmp) {
      out[c] = UNKNOWN;
    } else if (canFill) {
      out[c] = FILLED;
    } else if (canEmp) {
      out[c] = EMPTY;
    } else {
      return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation: apply solveLine to every dirty row/column until a fixed point.
// `state.work` counts line solves against the caller's deterministic budget.
// Returns 'solved' | 'stuck' | 'contradiction' | 'over' (budget exhausted).
// ---------------------------------------------------------------------------
function propagate(p, grid, state, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = p;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let changed = true;
  while (changed) {
    changed = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++state.work > state.budget) return 'over';
      if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          changed = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++state.work > state.budget) return 'over';
      if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(p, grid) {
  const { width: W, height: H, rows, cols } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const col = new Int8Array(H);
  for (let y = 0; y < H; y++) {
    if (!same(lineClueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClueOf(col), cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// One propagation trial: copy `grid`, set `cell` to `value`, propagate.
function trial(p, grid, cell, value, state) {
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(p.height);
  const dc = new Uint8Array(p.width);
  dr[(cell / p.width) | 0] = 1;
  dc[cell % p.width] = 1;
  const status = propagate(p, g, state, dr, dc);
  return { grid: g, status };
}

// ---------------------------------------------------------------------------
// Probing: try unknown cells both ways with propagation. A value that
// contradicts is ruled out; cells both surviving trials settle identically
// are fixed. Passes repeat until a full pass changes nothing.
//
// `maxTrials` bounds the TOTAL number of cells probed across all passes of
// this call (not per pass), and the scan resumes from a rotating cursor, so a
// capped call still makes progress wherever the deductions are, and repeated
// capped calls cover new cells instead of re-checking the same prefix.
// Mutates `grid`. Same status contract as propagate().
// ---------------------------------------------------------------------------
function probe(p, grid, state, maxTrials) {
  let status = propagate(p, grid, state);
  if (status !== 'stuck') return status;
  const n = grid.length;
  let trials = 0;
  let moved = true;
  while (moved && trials < maxTrials) {
    moved = false;
    const start = state.cursor % n;
    for (let step = 0; step < n && trials < maxTrials; step++) {
      const cell = (start + step) % n;
      if (grid[cell] !== UNKNOWN) continue;
      trials++;
      state.cursor = cell + 1;
      const a = trial(p, grid, cell, FILLED, state);
      if (a.status === 'over') return 'over';
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, cell, EMPTY, state);
      if (b.status === 'over') return 'over';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return 'contradiction';
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        // Both values survive: keep whatever both propagations agree on.
        for (let i = 0; i < n; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          status = propagate(p, grid, state);
          if (status !== 'stuck') return status;
        }
      }
      if (changed) moved = true;
      if (state.work > state.budget) return 'over';
    }
  }
  return countUnknown(grid) === 0 ? (verify(p, grid) ? 'solved' : 'contradiction') : 'stuck';
}

// Branch cell: the first unknown cell of the row or column with the fewest
// unknown cells — the most constrained line branches first.
function branchCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Depth-first search with nested guessing and backtracking. The root is fully
// probed first (on the practice set that alone nearly settles the medium
// puzzles); deeper nodes probe with a small rotating budget while the grid is
// still small enough for probing to pay, then branch on the most constrained
// line's first unknown cell, FILLED first. Children propagate incrementally
// from the guessed cell's row and column.
// ---------------------------------------------------------------------------
function solvePuzzle(p, budget) {
  const state = { work: 0, budget, cursor: 0 };
  let best = null; // most-determined consistent grid seen (fewest unknowns)
  let bestUnknown = Infinity;
  const note = (grid) => {
    const u = countUnknown(grid);
    if (u < bestUnknown) {
      bestUnknown = u;
      best = grid.slice();
    }
  };

  const visit = (grid, depth, seedRow, seedCol) => {
    if (state.work > state.budget) return null;
    let dr = null;
    let dc = null;
    if (seedRow >= 0) {
      dr = new Uint8Array(p.height);
      dc = new Uint8Array(p.width);
      dr[seedRow] = 1;
      dc[seedCol] = 1;
    }
    let status = propagate(p, grid, state, dr, dc);
    if (status === 'over' || status === 'contradiction') return null;
    if (status === 'solved') return grid;
    note(grid);
    const unknowns = countUnknown(grid);
    if (depth === 0) {
      status = probe(p, grid, state, Infinity);
    } else if (unknowns <= 700) {
      status = probe(p, grid, state, 48);
    }
    if (status === 'over' || status === 'contradiction') return null;
    if (status === 'solved') return grid;
    note(grid);
    if (state.work > state.budget) return null;
    const cell = branchCell(p, grid);
    if (cell < 0) return verify(p, grid) ? grid : null;
    const cx = cell % p.width;
    const cy = (cell / p.width) | 0;
    for (const value of [FILLED, EMPTY]) {
      const child = grid.slice();
      child[cell] = value;
      const found = visit(child, depth + 1, cy, cx);
      if (found) return found;
      if (state.work > state.budget) return null;
    }
    return null;
  };

  const solved = visit(new Int8Array(p.width * p.height), 0, -1, -1);
  if (solved) return solved;
  if (best) return best;
  // Nothing was ever propagated (budget already gone): an all-empty grid.
  return new Int8Array(p.width * p.height).fill(EMPTY);
}

// ---------------------------------------------------------------------------
// Puzzle / solution text.
// ---------------------------------------------------------------------------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Work budget per puzzle, in line solves: deterministic, scaled by puzzle
// area so the whole 10-puzzle set stays inside the 60 s wall on one CPU.
function workBudget(p) {
  const area = p.width * p.height;
  if (area <= 900) return 250000;
  if (area <= 2600) return 600000;
  return 180000;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle, workBudget(puzzle));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
