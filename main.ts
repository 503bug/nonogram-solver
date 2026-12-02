// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
//
// Approach (written from scratch for this entry):
//   1. Exact line solving: for every row and column, a forward/backward DP over
//      the block clues computes, for each cell, whether it can be empty and
//      whether it can be filled in some completion consistent with the cells
//      already decided. Cells forced one way in every completion are decided.
//      Lines are re-solved from a queue until a fixed point.
//   2. Probing: when propagation stalls, each unknown cell of the most
//      constrained lines is tried both ways; a value that contradicts the
//      clues rules itself out. Repeats until nothing moves.
//   3. Depth-first backtracking over the same propagation, branching on the
//      first unknown cell of the most constrained line.
//
// Deterministic by construction: no clock, no randomness, no environment
// input. Work is bounded by counted line solves, never by time, so two runs
// of the program write byte-identical outputs. Any puzzle left unsolved when
// its work budget runs out is still answered with a well-formed grid
// (unknown cells written '.'), so every instance is always answered.
//
// Usage: node main.ts reads /input/<id>/puzzle.txt and writes
// /output/<id>/solution.txt (MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override
// the directories for local runs).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- puzzle

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ------------------------------------------------------------ line solver
//
// Scratch buffers, sized for the largest line in a set (70 cells, at most
// 70 blocks). Reused by every line solve; all solving is sequential.
const MAXN = 71;
const fwd = new Uint8Array(MAXN * (MAXN + 1));
const bwd = new Uint8Array(MAXN * (MAXN + 1));
const prefE = new Int16Array(MAXN + 1);
const prefF = new Int16Array(MAXN + 1);
const diff = new Int16Array(MAXN + 2);
const canEmpty = new Uint8Array(MAXN);
const canFill = new Uint8Array(MAXN);
// endOk[j * (MAXN + 1) + e]: block j can be placed ending at e (occupying
// [e - clue[j], e)) with its prefix feasible and its separator (cell e,
// when e < n) empty-able. A block's separator is consumed by its own
// transition, so an end position is how a block can sit just before a cell.
const endOk = new Uint8Array(MAXN * (MAXN + 1));

// Solve one line exactly. `line` holds 0 unknown / 1 filled / 2 empty for
// its n cells, `clue` its block lengths. Every cell forced by the clue in
// every consistent completion is written into `line`.
// Returns the number of cells newly decided, or -1 on contradiction.
function solveLine(line, n, clue) {
  const k = clue.length;
  const W = MAXN + 1;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < n; i++) {
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;

  // fwd[j][i]: blocks 0..j-1 fit inside cells [0, i).
  fwd.fill(0, 0, (k + 1) * W);
  fwd[0] = 1;
  for (let j = 0; j <= k; j++) {
    const row = j * W;
    for (let i = 0; i < n; i++) {
      if (!fwd[row + i]) continue;
      if (line[i] !== FILLED) fwd[row + i + 1] = 1;
      if (j < k) {
        const L = clue[j];
        const e = i + L;
        if (e <= n && noEmpty(i, e) && (e === n || line[e] !== FILLED)) {
          fwd[(j + 1) * W + (e === n ? n : e + 1)] = 1;
        }
      }
    }
  }
  if (!fwd[k * W + n]) return -1;

  // bwd[j][i]: blocks j..k-1 fit inside cells [i, n).
  bwd.fill(0, 0, (k + 1) * W);
  bwd[k * W + n] = 1;
  for (let j = k; j >= 0; j--) {
    const row = j * W;
    for (let i = n; i >= 0; i--) {
      if (j === k) {
        bwd[row + i] = i === n ? 1 : line[i] !== FILLED && bwd[row + i + 1] ? 1 : 0;
        continue;
      }
      if (i === n) {
        bwd[row + i] = 0;
        continue;
      }
      let v = line[i] !== FILLED && bwd[row + i + 1] ? 1 : 0;
      if (!v) {
        const L = clue[j];
        const e = i + L;
        if (
          e <= n &&
          noEmpty(i, e) &&
          (e === n || line[e] !== FILLED) &&
          bwd[(j + 1) * W + (e === n ? n : e + 1)]
        ) {
          v = 1;
        }
      }
      bwd[row + i] = v;
    }
  }

  // Every placeable block: block j starting at s, with its prefix feasible
  // and its suffix feasible. Mark its span with a difference array (for
  // the filled check) and record its end position (for the empty check).
  diff.fill(0, 0, n + 2);
  endOk.fill(0, 0, k * W);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= n; s++) {
      if (!fwd[j * W + s]) continue;
      if (!noEmpty(s, s + L)) continue;
      const e = s + L;
      if (e < n && line[e] === FILLED) continue;
      if (!bwd[(j + 1) * W + (e === n ? n : e + 1)]) continue;
      diff[s]++;
      diff[e]--;
      endOk[j * W + e] = 1;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    canFill[p] = run > 0 && line[p] !== EMPTY ? 1 : 0;
  }

  // A cell may be empty when some split of the blocks covers both sides of
  // it with the cell itself empty. Two cases: either j blocks already fit
  // in [0, p) with p itself still free, or block j-1 ends exactly at p,
  // so p is that block's separator.
  for (let p = 0; p < n; p++) {
    if (line[p] === FILLED) {
      canEmpty[p] = 0;
      continue;
    }
    let ok = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + p] && bwd[j * W + p + 1]) {
        ok = 1;
        break;
      }
      if (j >= 1 && endOk[(j - 1) * W + p] && bwd[j * W + p + 1]) {
        ok = 1;
        break;
      }
    }
    canEmpty[p] = ok;
  }

  let decided = 0;
  for (let p = 0; p < n; p++) {
    if (line[p] !== UNKNOWN) continue;
    if (!canEmpty[p] && !canFill[p]) return -1;
    if (!canEmpty[p]) {
      line[p] = FILLED;
      decided++;
    } else if (!canFill[p]) {
      line[p] = EMPTY;
      decided++;
    }
  }
  return decided;
}

// ------------------------------------------------------------ propagation
//
// A solving state: the grid plus how many cells are still unknown.
// Line ids: 0..h-1 are rows, h..h+w-1 are columns.
function propagate(p, st, budget, seeds) {
  const { width: w, height: h } = p;
  const total = w + h;
  const q = [];
  const inQ = new Uint8Array(total);
  let qh = 0;
  let qt = 0;
  const push = (id) => {
    if (!inQ[id]) {
      inQ[id] = 1;
      q[qt++] = id;
    }
  };
  if (seeds) {
    for (const id of seeds) push(id);
  } else {
    for (let id = 0; id < total; id++) push(id);
  }
  const colBuf = new Int8Array(h);
  const snap = new Int8Array(71);
  while (qh < qt) {
    if (budget.work >= budget.limit) return 'stuck';
    const id = q[qh++];
    inQ[id] = 0;
    let decided = 0;
    if (id < h) {
      // Row id: contiguous slice of the grid.
      const y = id;
      const line = st.grid.subarray(y * w, (y + 1) * w);
      snap.set(line);
      budget.work++;
      decided = solveLine(line, w, p.rows[y]);
      if (decided < 0) return 'contradiction';
      if (decided > 0) {
        st.unknown -= decided;
        for (let x = 0; x < w; x++) {
          if (line[x] !== snap[x]) push(h + x);
        }
      }
    } else {
      // Column id - h: strided; solve a copy, write back the changes.
      const x = id - h;
      for (let y = 0; y < h; y++) colBuf[y] = st.grid[y * w + x];
      snap.set(colBuf.subarray(0, h));
      budget.work++;
      decided = solveLine(colBuf, h, p.cols[x]);
      if (decided < 0) return 'contradiction';
      if (decided > 0) {
        st.unknown -= decided;
        for (let y = 0; y < h; y++) {
          if (colBuf[y] !== snap[y]) {
            st.grid[y * w + x] = colBuf[y];
            push(y);
          }
        }
      }
    }
  }
  return st.unknown === 0 ? 'solved' : 'stuck';
}

// The lines crossing one cell, for seeding propagation after a single set.
function linesOf(p, cell) {
  const x = cell % p.width;
  const y = (cell / p.width) | 0;
  return [y, p.height + x];
}

// Count the unknown cells of every line; returns the line (row or column)
// with the fewest unknowns above zero, or null when the grid is decided.
function mostConstrainedLine(p, st) {
  const { width: w, height: h } = p;
  let best = null;
  let bestCount = Infinity;
  for (let y = 0; y < h; y++) {
    let c = 0;
    for (let x = 0; x < w; x++) if (st.grid[y * w + x] === UNKNOWN) c++;
    if (c > 0 && c < bestCount) {
      bestCount = c;
      best = { kind: 'row', index: y };
      if (c === 1) return best;
    }
  }
  for (let x = 0; x < w; x++) {
    let c = 0;
    for (let y = 0; y < h; y++) if (st.grid[y * w + x] === UNKNOWN) c++;
    if (c > 0 && c < bestCount) {
      bestCount = c;
      best = { kind: 'col', index: x };
      if (c === 1) return best;
    }
  }
  return best;
}

function lineCells(p, line) {
  const cells = [];
  if (line.kind === 'row') {
    const y = line.index;
    for (let x = 0; x < p.width; x++) cells.push(y * p.width + x);
  } else {
    const x = line.index;
    for (let y = 0; y < p.height; y++) cells.push(y * p.width + x);
  }
  return cells;
}

// ---------------------------------------------------------------- probing
//
// Try every unknown cell of the most constrained lines both ways, and take
// everything both trials agree on. A value that contradicts the clues rules
// itself out (the other trial's whole grid is then valid, since that value
// is forced); a cell both trials decide the same way is decided in every
// completion, whether or not either trial contradicts. Returns 'solved',
// 'stuck' or 'contradiction'. The state is
// at a propagation fixed point on entry, and the loop keeps it there with
// seeded propagation after each fix, so no full re-propagation is needed.
//
// A cell is not retried while nothing in its row or column changed since
// its last trial: a trial's outcome can only turn on the cells of those two
// lines first, and retrying an unchanged cell only repeats the same work.
// (Probing is a heuristic — anything it skips, the backtracking search
// below still covers.)
function probe(p, st, budget) {
  let r = propagate(p, st, budget, null);
  if (r !== 'stuck') return r;
  const { width: w, height: h } = p;
  const lineDecided = new Int32Array(w + h);
  const triedRow = new Int32Array(w * h).fill(-1);
  const triedCol = new Int32Array(w * h).fill(-1);
  // Decided-cell counts per line, refreshed after every change to the real
  // grid (a fix's propagation can cascade into any line).
  const refreshDecided = () => {
    for (let y = 0; y < h; y++) {
      let c = 0;
      for (let x = 0; x < w; x++) if (st.grid[y * w + x] !== UNKNOWN) c++;
      lineDecided[y] = c;
    }
    for (let x = 0; x < w; x++) {
      let c = 0;
      for (let y = 0; y < h; y++) if (st.grid[y * w + x] !== UNKNOWN) c++;
      lineDecided[h + x] = c;
    }
  };
  refreshDecided();
  for (;;) {
    if (budget.work >= budget.limit) return 'stuck';
    if (st.unknown === 0) return 'solved';
    // Lines ordered by fewest unknowns first; probe them until one fixes a
    // cell, then start over from the new fixed point.
    const lines = [];
    for (let y = 0; y < h; y++) {
      let c = 0;
      for (let x = 0; x < w; x++) if (st.grid[y * w + x] === UNKNOWN) c++;
      if (c > 0) lines.push({ kind: 'row', index: y, count: c });
    }
    for (let x = 0; x < w; x++) {
      let c = 0;
      for (let y = 0; y < h; y++) if (st.grid[y * w + x] === UNKNOWN) c++;
      if (c > 0) lines.push({ kind: 'col', index: x, count: c });
    }
    lines.sort((a, b) => a.count - b.count);
    let fixed = false;
    let solved = false;
    for (const line of lines) {
      if (fixed || solved) break;
      const cells = lineCells(p, line).filter((c) => st.grid[c] === UNKNOWN);
      for (const cell of cells) {
        if (st.grid[cell] !== UNKNOWN) continue;
        const y = (cell / w) | 0;
        const x = cell % w;
        if (triedRow[cell] === lineDecided[y] && triedCol[cell] === lineDecided[h + x]) {
          continue;
        }
        if (budget.work >= budget.limit) return 'stuck';
        // Trial A: the cell filled. Trial B: the cell empty.
        const ta = { grid: st.grid.slice(), unknown: st.unknown };
        ta.grid[cell] = FILLED;
        ta.unknown--;
        const ra = propagate(p, ta, budget, linesOf(p, cell));
        if (ra === 'solved') {
          st.grid.set(ta.grid);
          st.unknown = 0;
          return 'solved';
        }
        const tb = { grid: st.grid.slice(), unknown: st.unknown };
        tb.grid[cell] = EMPTY;
        tb.unknown--;
        const rb = propagate(p, tb, budget, linesOf(p, cell));
        if (rb === 'solved') {
          st.grid.set(tb.grid);
          st.unknown = 0;
          return 'solved';
        }
        if (ra === 'contradiction' && rb === 'contradiction') return 'contradiction';
        if (ra === 'contradiction' || rb === 'contradiction') {
          // One value is impossible, so the other is forced, and every
          // decision its trial made is valid: adopt that trial whole.
          const good = ra === 'contradiction' ? tb : ta;
          st.grid.set(good.grid);
          st.unknown = good.unknown;
          refreshDecided();
          fixed = true;
          break;
        }
        // Both values stay consistent: adopt every cell both trials
        // decided the same way, then propagate from those cells' lines.
        const seeds = [];
        const seen = new Set();
        for (let i = 0; i < st.grid.length; i++) {
          if (st.grid[i] === UNKNOWN && ta.grid[i] !== UNKNOWN && ta.grid[i] === tb.grid[i]) {
            st.grid[i] = ta.grid[i];
            st.unknown--;
            const sRow = (i / w) | 0;
            const sCol = h + (i % w);
            if (!seen.has(sRow)) {
              seen.add(sRow);
              seeds.push(sRow);
            }
            if (!seen.has(sCol)) {
              seen.add(sCol);
              seeds.push(sCol);
            }
          }
        }
        if (seeds.length > 0) {
          const r2 = propagate(p, st, budget, seeds);
          if (r2 === 'solved') return 'solved';
          if (r2 === 'contradiction') return 'contradiction';
          refreshDecided();
          fixed = true;
          break;
        }
        triedRow[cell] = lineDecided[y];
        triedCol[cell] = lineDecided[h + x];
        if (fixed || solved) break;
      }
    }
    if (solved) return 'solved';
    if (!fixed) return 'stuck';
  }
}

// -------------------------------------------------------------- backtracking

const MAX_DEPTH = 400;

// Depth-first search. The state is at a propagation fixed point on entry
// (probe left it there), so each branch only re-propagates from the lines
// crossing the cell just set. Returns true when the state holds a solution.
function dfs(p, st, budget, nodes, depth) {
  if (st.unknown === 0) return true;
  if (budget.work >= budget.limit || nodes.count >= nodes.limit) return false;
  if (depth >= MAX_DEPTH) return false;
  const line = mostConstrainedLine(p, st);
  if (!line) return true;
  const cell = lineCells(p, line).find((c) => st.grid[c] === UNKNOWN);
  if (cell === undefined) return true;
  for (const val of [FILLED, EMPTY]) {
    if (budget.work >= budget.limit || nodes.count >= nodes.limit) return false;
    nodes.count++;
    const trial = { grid: st.grid.slice(), unknown: st.unknown };
    trial.grid[cell] = val;
    trial.unknown--;
    const r = propagate(p, trial, budget, linesOf(p, cell));
    if (r === 'solved') {
      st.grid.set(trial.grid);
      st.unknown = 0;
      return true;
    }
    if (r === 'contradiction') continue;
    if (dfs(p, trial, budget, nodes, depth + 1)) {
      st.grid.set(trial.grid);
      st.unknown = trial.unknown;
      return true;
    }
  }
  return false;
}

// ------------------------------------------------------------- one puzzle

function solvePuzzle(p, budget) {
  const st = { grid: new Int8Array(p.width * p.height), unknown: p.width * p.height };
  const r = propagate(p, st, budget, null);
  if (r === 'solved') return st;
  if (r === 'contradiction') return st;
  const pr = probe(p, st, budget);
  if (pr === 'solved') return st;
  if (pr === 'contradiction') return st;
  const nodes = { count: 0, limit: 1000000 };
  dfs(p, st, budget, nodes, 0);
  return st;
}

// ------------------------------------------------------------------- main
//
// Total work budget, counted in line solves, shared across the set in
// equal shares: small puzzles first, each taking an equal share of what is
// left, unspent work rolling on to the harder ones. Equal shares, not
// area shares, because the four largest puzzles take the bulk of the area
// yet are beyond this solver's reach, and an area split would starve the
// mid-size puzzles that can actually be solved. The number was set from
// the practice set's measured work (the six smaller puzzles take about
// 63,000 line solves together) with headroom for a harder drawn set and a
// slower sandbox; the program never reads the clock.
const TOTAL_WORK = 500000;

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) {
      row += grid[y * p.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({
    id,
    p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
  }));
  puzzles.sort((a, b) => a.p.width * a.p.height - b.p.width * b.p.height);
  let remaining = puzzles.length;
  let spent = 0;
  for (const { id, p } of puzzles) {
    const share = Math.max(1000, Math.floor((TOTAL_WORK - spent) / remaining));
    remaining--;
    const budget = { work: 0, limit: share };
    const st = solvePuzzle(p, budget);
    spent += budget.work;
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(p, st.grid));
  }
}

main();
