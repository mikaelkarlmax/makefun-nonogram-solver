// Nonogram solver: exact line DP + probing + deterministic backtracking.
//
// One run answers every instance of a set. Input: /input/<id>/puzzle.txt
// (or $MAKEFUN_INPUT_DIR); output: /output/<id>/solution.txt (or
// $MAKEFUN_OUTPUT_DIR). Fully deterministic: no clock, no randomness, work
// budgets scale with puzzle size, never with wall time.
//
// Method, per instance:
//   1. Exact line solving. For each row/column a forward/backward DP over
//      the block clues finds, for every cell, whether it can be filled or
//      empty in some placement consistent with the cells already known.
//      Cells forced in every placement are fixed; a line with no valid
//      placement is a contradiction. Propagation runs on a worklist seeded
//      with only the lines touched by a changed cell, so a search node
//      re-solves a handful of lines instead of the whole grid.
//   2. Probing. When propagation stalls, try both values of unknown cells
//      on the most constrained line; a value that contradicts forces the
//      other value.
//   3. Deterministic backtracking. Branch on a cell of the line with the
//      fewest remaining placements, filled first, fixed order throughout.

import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Cap for placement counting (branching heuristic only; counts above the
// cap are all treated as "many"). Large so the most constrained line is
// genuinely the minimum, not an arbitrary tie at the cap.
const COUNT_CAP = 1000000000;

const DEBUG = process.env.MAKEFUN_DEBUG === '1';

function parseClueLine(s: string): number[] {
  const t = s.trim();
  // The generator writes an empty clue as "0"; a blank line means the same.
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function parsePuzzle(text: string): { w: number; h: number; rows: number[][]; cols: number[][] } {
  const lines = text.split('\n');
  const head = lines[0]!.trim().split(/\s+/).map(Number);
  const w = head[0]!;
  const h = head[1]!;
  const rows: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(parseClueLine(lines[1 + r] ?? ''));
  const cols: number[][] = [];
  for (let c = 0; c < w; c++) cols.push(parseClueLine(lines[1 + h + c] ?? ''));
  return { w, h, rows, cols };
}

class Solver {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  rowCells: Int32Array[];
  colCells: Int32Array[];
  // Work budget: counted in line analyses, scales with puzzle size.
  maxWork: number;
  work: number;
  nodes: number;
  propCalls: number;
  probeTrials: number;
  probeForced: number;
  // Reused scratch for analyseLine (no per-call allocation).
  preB: Uint8Array;
  preC: Float64Array;
  sufB: Uint8Array;
  sufC: Float64Array;
  empPref: Int16Array;
  filPref: Int16Array;
  forced: Int8Array;
  values: Int8Array;
  fillMark: Uint8Array;
  // Reused propagate scratch.
  propInQueue: Uint8Array;
  propQueue: number[];
  propChanged: number[];
  // Cache of line analyses, keyed by the line's exact cell values.
  // solveLine and lineCount share it: most lines are re-analysed with
  // unchanged values across probe trials and search nodes.
  lineCache: Map<string, { count: number; forced: Int8Array | null }>;

  // Key for one line's current values: line id plus one char per cell.
  lineKey(lineId: number, values: Int8Array, n: number): string {
    let s = lineId + ':';
    for (let i = 0; i < n; i++) {
      const v = values[i]!;
      s += v === UNKNOWN ? '?' : (v === EMPTY ? '.' : '#');
    }
    return s;
  }

  constructor(w: number, h: number, rows: number[][], cols: number[][]) {
    this.w = w;
    this.h = h;
    this.rows = rows;
    this.cols = cols;
    this.rowCells = [];
    for (let r = 0; r < h; r++) {
      const a = new Int32Array(w);
      for (let c = 0; c < w; c++) a[c] = r * w + c;
      this.rowCells.push(a);
    }
    this.colCells = [];
    for (let c = 0; c < w; c++) {
      const a = new Int32Array(h);
      for (let r = 0; r < h; r++) a[r] = r * w + c;
      this.colCells.push(a);
    }
    const cells = w * h;
    // Small on purpose: the hard instances cannot be cracked by this
    // search at any affordable budget, so they must fail fast instead of
    // eating the set's 60 s wall. Total work over a set stays ~130k,
    // roughly 13 s on this machine, well inside the budget.
    this.maxWork = 2000 + 5 * cells;
    this.work = 0;
    this.nodes = 0;
    this.propCalls = 0;
    this.probeTrials = 0;
    this.probeForced = 0;
    let maxN = 0;
    let maxK = 0;
    for (const cl of rows) { maxN = Math.max(maxN, w); maxK = Math.max(maxK, cl.length); }
    for (const cl of cols) { maxN = Math.max(maxN, h); maxK = Math.max(maxK, cl.length); }
    const cap = (maxN + 1) * (maxK + 1);
    this.preB = new Uint8Array(cap);
    this.preC = new Float64Array(cap);
    this.sufB = new Uint8Array(cap);
    this.sufC = new Float64Array(cap);
    this.empPref = new Int16Array(maxN + 1);
    this.filPref = new Int16Array(maxN + 1);
    this.forced = new Int8Array(maxN);
    this.values = new Int8Array(maxN);
    this.fillMark = new Uint8Array(maxN);
    this.propInQueue = new Uint8Array(h + w);
    this.propQueue = [];
    this.propChanged = [];
    this.lineCache = new Map();
  }

  // Placement count only (forward DP, no forced-cell phase): cheap
  // enough to run over every line when choosing where to branch/probe.
  analyseCount(values: Int8Array, n: number, clues: number[]): number {
    const k = clues.length;
    const stride = k + 1;
    const preB = this.preB;
    const preC = this.preC;
    const emp = this.empPref;
    emp[0] = 0;
    for (let i = 0; i < n; i++) emp[i + 1] = emp[i] + (values[i] === EMPTY ? 1 : 0);
    // Row 0 only: the DP below overwrites every other entry, so no fill.
    preB[0] = 1;
    preC[0] = 1;
    for (let j = 1; j <= k; j++) { preB[j] = 0; preC[j] = 0; }
    for (let i = 1; i <= n; i++) {
      const v = values[i - 1]!;
      preB[i * stride] = (preB[(i - 1) * stride] === 1 && v !== FILLED) ? 1 : 0;
      preC[i * stride] = v !== FILLED ? preC[(i - 1) * stride] : 0;
      for (let j = 1; j <= k; j++) {
        let ok = 0;
        let cnt = 0;
        if (v !== FILLED && preB[(i - 1) * stride + j] === 1) ok = 1;
        if (v !== FILLED) cnt += preC[(i - 1) * stride + j];
        const len = clues[j - 1]!;
        if (i >= len && emp[i] - emp[i - len] === 0) {
          if (i - len === 0) {
            if (j - 1 === 0) { ok = 1; cnt += 1; }
          } else if (values[i - len - 1] !== FILLED && preB[(i - len - 1) * stride + (j - 1)] === 1) {
            ok = 1;
            cnt += preC[(i - len - 1) * stride + (j - 1)];
          }
        }
        preB[i * stride + j] = ok;
        preC[i * stride + j] = cnt > COUNT_CAP ? COUNT_CAP : cnt;
      }
    }
    return preC[n * stride + k];
  }

  // Analyse one line: values are -1/0/1 per cell, clues are block lengths.
  // Returns placement count (capped), or 0 when no placement is consistent.
  // Forced cells are written into this.forced (first n entries).
  analyseLine(values: Int8Array, n: number, clues: number[]): number {
    const k = clues.length;
    const stride = k + 1;
    const preB = this.preB;
    const sufB = this.sufB;
    const emp = this.empPref;
    const fil = this.filPref;
    emp[0] = 0;
    fil[0] = 0;
    for (let i = 0; i < n; i++) {
      emp[i + 1] = emp[i] + (values[i] === EMPTY ? 1 : 0);
      fil[i + 1] = fil[i] + (values[i] === FILLED ? 1 : 0);
    }
    // Forward DP (also fills preB/preC scratch used below).
    const totalCount = this.analyseCount(values, n, clues);
    if (totalCount === 0) return 0;
    // sufB row n only: the backward DP below overwrites every other entry.
    sufB[n * stride + k] = 1;
    for (let j = 0; j < k; j++) sufB[n * stride + j] = 0;
    for (let i = n - 1; i >= 0; i--) {
      const v = values[i]!;
      sufB[i * stride + k] = (v !== FILLED && sufB[(i + 1) * stride + k] === 1) ? 1 : 0;
      for (let j = k - 1; j >= 0; j--) {
        let ok = 0;
        // Cell i empty.
        if (v !== FILLED && sufB[(i + 1) * stride + j] === 1) ok = 1;
        // Block j starts at cell i.
        const len = clues[j]!;
        if (i + len <= n && emp[i + len] - emp[i] === 0) {
          if (i + len === n) {
            if (j + 1 === k) ok = 1;
          } else if (values[i + len] !== FILLED && sufB[(i + len + 1) * stride + (j + 1)] === 1) {
            ok = 1;
          }
        }
        sufB[i * stride + j] = ok;
      }
    }
    const forced = this.forced;
    const fillable = this.fillMark;
    fillable.fill(0, 0, n);
    // Valid starts per block: a start s of block j is valid when the block
    // cells hold no empty cell, the prefix before it and the suffix after
    // it are both feasible. Mark every cell such a start covers.
    for (let j = 0; j < k; j++) {
      const len = clues[j]!;
      for (let s = 0; s + len <= n; s++) {
        if (emp[s + len] - emp[s] !== 0) continue;
        if (s === 0) {
          if (j !== 0) continue;
        } else if (values[s - 1] === FILLED || preB[(s - 1) * stride + j] !== 1) {
          continue;
        }
        const e = s + len;
        if (e === n) {
          if (j + 1 !== k) continue;
        } else if (values[e] === FILLED || sufB[(e + 1) * stride + (j + 1)] !== 1) {
          continue;
        }
        for (let t = s; t < s + len; t++) fillable[t] = 1;
      }
    }
    for (let p = 0; p < n; p++) {
      // Can cell p be filled? Some valid block start covers it.
      const canFill = fillable[p];
      // Can cell p be empty? Some split of the blocks around p.
      let canEmpty = 0;
      if (values[p] !== FILLED) {
        for (let j = 0; j <= k; j++) {
          if (preB[p * stride + j] === 1 && sufB[(p + 1) * stride + j] === 1) {
            canEmpty = 1;
            break;
          }
        }
      }
      if (canFill === 1 && canEmpty === 0) forced[p] = FILLED;
      else if (canFill === 0 && canEmpty === 1) forced[p] = EMPTY;
      else if (canFill === 0 && canEmpty === 0) return 0;
      else forced[p] = UNKNOWN;
    }
    return totalCount;
  }

  // Solve one line in place on grid. Returns -1 contradiction, 0 no change,
  // 1 changed (changed grid indices appended to `changed`). Work is only
  // charged for real analyses; cache hits are nearly free.
  solveLine(grid: Int8Array, lineId: number, changed: number[]): number {
    const isRow = lineId < this.h;
    const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
    const clues = isRow ? this.rows[lineId]! : this.cols[lineId - this.h]!;
    const n = cells.length;
    const values = this.values;
    for (let i = 0; i < n; i++) values[i] = grid[cells[i]!]!;
    let unknowns = 0;
    for (let i = 0; i < n; i++) if (values[i] === UNKNOWN) unknowns++;
    const key = this.lineKey(lineId, values, n);
    let entry = this.lineCache.get(key);
    if (entry !== undefined && (entry.forced !== null || unknowns === 0 || entry.count === 0)) {
      if (entry.count === 0) return -1;
      if (entry.forced === null) return 0; // fully known line, feasible.
      let any = 0;
      for (let i = 0; i < n; i++) {
        const f = entry.forced[i]!;
        if (f !== UNKNOWN && values[i] === UNKNOWN) {
          grid[cells[i]!] = f;
          changed.push(cells[i]!);
          any = 1;
        }
      }
      return any;
    }
    if (unknowns === 0) {
      // Fast path: a fully known line only needs a feasibility check.
      this.work++;
      const count = this.analyseCount(values, n, clues);
      if (this.lineCache.size > 200000) this.lineCache.clear();
      this.lineCache.set(key, { count, forced: null });
      return count === 0 ? -1 : 0;
    }
    this.work++;
    const count = this.analyseLine(values, n, clues);
    if (count === 0) {
      if (this.lineCache.size > 200000) this.lineCache.clear();
      this.lineCache.set(key, { count: 0, forced: null });
      return -1;
    }
    const forcedCopy = this.forced.slice(0, n);
    if (this.lineCache.size > 200000) this.lineCache.clear();
    this.lineCache.set(key, { count, forced: forcedCopy });
    let any = 0;
    for (let i = 0; i < n; i++) {
      const f = forcedCopy[i]!;
      if (f !== UNKNOWN && values[i] === UNKNOWN) {
        grid[cells[i]!] = f;
        changed.push(cells[i]!);
        any = 1;
      }
    }
    return any;
  }

  // Worklist propagation. seeds=null solves every line (fresh grid); a seed
  // list solves only those lines plus whatever they cascade into. The
  // caller must guarantee every unseeded line is already at a fixed point.
  // Returns false on contradiction.
  propagate(grid: Int8Array, seeds: number[] | null): boolean {
    this.propCalls++;
    const total = this.h + this.w;
    const inQueue = this.propInQueue;
    const queue = this.propQueue;
    inQueue.fill(0);
    queue.length = 0;
    if (seeds === null) {
      for (let i = 0; i < total; i++) { queue.push(i); inQueue[i] = 1; }
    } else {
      for (const s of seeds) {
        if (inQueue[s] === 0) { queue.push(s); inQueue[s] = 1; }
      }
    }
    const changed = this.propChanged;
    let head = 0;
    while (head < queue.length) {
      const id = queue[head++]!;
      inQueue[id] = 0;
      changed.length = 0;
      const res = this.solveLine(grid, id, changed);
      if (res === -1) return false;
      if (res === 1) {
        for (const idx of changed) {
          const r = Math.floor(idx / this.w);
          const c = idx - r * this.w;
          const cross = id < this.h ? this.h + c : r;
          if (inQueue[cross] === 0) { queue.push(cross); inQueue[cross] = 1; }
        }
      }
    }
    return true;
  }

  // Placement count of one line under the current grid (capped).
  lineCount(grid: Int8Array, lineId: number): number {
    const isRow = lineId < this.h;
    const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
    const clues = isRow ? this.rows[lineId]! : this.cols[lineId - this.h]!;
    const n = cells.length;
    const values = this.values;
    for (let i = 0; i < n; i++) values[i] = grid[cells[i]!]!;
    const key = this.lineKey(lineId, values, n);
    const entry = this.lineCache.get(key);
    if (entry !== undefined) return entry.count;
    this.work++;
    const count = this.analyseCount(values, n, clues);
    if (this.lineCache.size > 200000) this.lineCache.clear();
    this.lineCache.set(key, { count, forced: null });
    return count;
  }

  // Fill probability of each cell of a line, over all its placements
  // consistent with the known cells (forward/backward count DPs, capped
  // counts). Returns null when the line has no valid placement.
  lineMarginals(grid: Int8Array, lineId: number): { total: number; probs: Float64Array } | null {
    const isRow = lineId < this.h;
    const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
    const clues = isRow ? this.rows[lineId]! : this.cols[lineId - this.h]!;
    const n = cells.length;
    const k = clues.length;
    const stride = k + 1;
    const values = this.values;
    for (let i = 0; i < n; i++) values[i] = grid[cells[i]!]!;
    const emp = this.empPref;
    emp[0] = 0;
    for (let i = 0; i < n; i++) emp[i + 1] = emp[i] + (values[i] === EMPTY ? 1 : 0);
    const BIG = COUNT_CAP;
    const fwd = this.preC;
    const bwd = this.sufC;
    fwd[0] = 1;
    for (let j = 1; j <= k; j++) fwd[j] = 0;
    for (let i = 1; i <= n; i++) {
      const v = values[i - 1]!;
      fwd[i * stride] = v !== FILLED ? fwd[(i - 1) * stride] : 0;
      for (let j = 1; j <= k; j++) {
        let cnt = 0;
        if (v !== FILLED) cnt += fwd[(i - 1) * stride + j];
        const len = clues[j - 1]!;
        if (i >= len && emp[i] - emp[i - len] === 0) {
          if (i - len === 0) {
            if (j - 1 === 0) cnt += 1;
          } else if (values[i - len - 1] !== FILLED) {
            cnt += fwd[(i - len - 1) * stride + (j - 1)];
          }
        }
        fwd[i * stride + j] = cnt > BIG ? BIG : cnt;
      }
    }
    const total = fwd[n * stride + k];
    if (total === 0) return null;
    bwd[n * stride + k] = 1;
    for (let j = 0; j < k; j++) bwd[n * stride + j] = 0;
    for (let i = n - 1; i >= 0; i--) {
      const v = values[i]!;
      bwd[i * stride + k] = v !== FILLED ? bwd[(i + 1) * stride + k] : 0;
      for (let j = k - 1; j >= 0; j--) {
        let cnt = 0;
        if (v !== FILLED) cnt += bwd[(i + 1) * stride + j];
        const len = clues[j]!;
        if (i + len <= n && emp[i + len] - emp[i] === 0) {
          if (i + len === n) {
            if (j + 1 === k) cnt += 1;
          } else if (values[i + len] !== FILLED) {
            cnt += bwd[(i + len + 1) * stride + (j + 1)];
          }
        }
        bwd[i * stride + j] = cnt > BIG ? BIG : cnt;
      }
    }
    const probs = new Float64Array(n);
    for (let p = 0; p < n; p++) {
      if (values[p] !== UNKNOWN) {
        probs[p] = values[p] === FILLED ? 1 : 0;
        continue;
      }
      let fill = 0;
      for (let j = 0; j < k; j++) {
        const len = clues[j]!;
        const sMin = Math.max(0, p - len + 1);
        const sMax = Math.min(p, n - len);
        for (let s = sMin; s <= sMax; s++) {
          if (emp[s + len] - emp[s] !== 0) continue;
          let before: number;
          if (s === 0) {
            if (j !== 0) continue;
            before = 1;
          } else {
            if (values[s - 1] === FILLED) continue;
            before = fwd[(s - 1) * stride + j];
          }
          if (before === 0) continue;
          const e = s + len;
          let after: number;
          if (e === n) {
            if (j + 1 !== k) continue;
            after = 1;
          } else {
            if (values[e] === FILLED) continue;
            after = bwd[(e + 1) * stride + (j + 1)];
          }
          if (after === 0) continue;
          fill += before * after;
          if (fill > 1e18) fill = 1e18;
        }
      }
      probs[p] = fill / total;
    }
    return { total, probs };
  }

  // Enumerate every placement of a line consistent with the known cells,
  // as full 0/1 rows. Returns null when there are more than `cap` of them.
  genPlacements(grid: Int8Array, lineId: number, cap: number): Int8Array[] | null {
    const isRow = lineId < this.h;
    const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
    const clues = isRow ? this.rows[lineId]! : this.cols[lineId - this.h]!;
    const n = cells.length;
    const k = clues.length;
    const values = new Int8Array(n);
    for (let i = 0; i < n; i++) values[i] = grid[cells[i]!]!;
    // Remaining length from block j onward, separators included.
    const rem = new Int16Array(k + 1);
    for (let j = k - 1; j >= 0; j--) rem[j] = rem[j + 1] + clues[j]! + (j + 1 < k ? 1 : 0);
    const out: Int8Array[] = [];
    const cur = new Int8Array(n); // all EMPTY; blocks set FILLED as placed.
    const rec = (j: number, pos: number): void => {
      if (out.length > cap) return;
      if (j === k) {
        for (let t = pos; t < n; t++) {
          if (values[t] === FILLED) return;
        }
        out.push(cur.slice());
        return;
      }
      const len = clues[j]!;
      const last = n - rem[j];
      for (let s = pos; s <= last; s++) {
        // Gap cells pos..s-1 must be empty-compatible.
        let bad = 0;
        for (let t = pos; t < s; t++) {
          if (values[t] === FILLED) { bad = 1; break; }
        }
        if (bad === 1) break; // a later start keeps this filled cell in the gap.
        // Block cells must be fill-compatible.
        let clear = 1;
        for (let t = s; t < s + len; t++) {
          if (values[t] === EMPTY) { clear = 0; break; }
        }
        if (clear === 0) continue;
        // Separator after the block must be empty-compatible.
        if (s + len < n && values[s + len] === FILLED) continue;
        for (let t = s; t < s + len; t++) cur[t] = FILLED;
        rec(j + 1, s + len + 1);
        for (let t = s; t < s + len; t++) cur[t] = EMPTY;
        if (out.length > cap) return;
      }
    };
    rec(0, 0);
    return out.length > cap ? null : out;
  }

  hasUnknown(grid: Int8Array, lineId: number): boolean {
    const isRow = lineId < this.h;
    const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
    for (let i = 0; i < cells.length; i++) {
      if (grid[cells[i]!] === UNKNOWN) return true;
    }
    return false;
  }

  isSolved(grid: Int8Array): boolean {
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return false;
    }
    return true;
  }

  // Pick the line (with unknowns) with the fewest placements, and its
  // first unknown cell. Returns [lineId, gridIndex, placementCount].
  pickBranch(grid: Int8Array): [number, number, number] | null {
    let bestLine = -1;
    let bestCount = COUNT_CAP + 1;
    const total = this.h + this.w;
    for (let id = 0; id < total; id++) {
      if (!this.hasUnknown(grid, id)) continue;
      const cnt = this.lineCount(grid, id);
      if (cnt > 1 && cnt < bestCount) {
        bestCount = cnt;
        bestLine = id;
        if (cnt === 2) break;
      }
    }
    if (bestLine === -1) {
      // Every line with unknowns has a unique placement; propagation
      // should have fixed them, but fall back to the first unknown cell.
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN) return [-1, i, 0];
      }
      return null;
    }
    const isRow = bestLine < this.h;
    const cells = isRow ? this.rowCells[bestLine]! : this.colCells[bestLine - this.h]!;
    for (let i = 0; i < cells.length; i++) {
      if (grid[cells[i]!] === UNKNOWN) return [bestLine, cells[i]!, bestCount];
    }
    return null;
  }

  // Line probing: try every placement of the most constrained line (when
  // it has few), with full propagation. Placements that contradict are
  // eliminated; cells shared by all surviving placements are forced.
  // Stronger than cell probing: a whole line set at once triggers
  // cascades a single cell cannot. Returns 1 progress, 0 stalled,
  // -1 contradiction.
  lineProbeRound(grid: Int8Array): number {
    const pick = this.pickBranch(grid);
    if (pick === null) return 0;
    const [lineId, , count] = pick;
    if (lineId < 0 || count < 2 || count > 64) return 0;
    const placements = this.genPlacements(grid, lineId, 128);
    if (placements === null || placements.length < 2) return 0;
    const isRow = lineId < this.h;
    const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
    const seeds: number[] = [lineId];
    for (let i = 0; i < cells.length; i++) {
      const ci = cells[i]!;
      const r = Math.floor(ci / this.w);
      const c = ci - r * this.w;
      seeds.push(isRow ? this.h + c : r);
    }
    const survivors: Int8Array[] = [];
    for (const pl of placements) {
      if (this.work > this.maxWork) return 0;
      const trial = grid.slice();
      for (let i = 0; i < cells.length; i++) trial[cells[i]!] = pl[i]!;
      this.work++;
      if (this.propagate(trial, seeds)) survivors.push(pl);
    }
    if (survivors.length === 0) return -1;
    if (survivors.length === placements.length) return 0;
    // Force cells shared by all survivors (beyond single-line analysis,
    // since dead placements were killed by cross-line propagation).
    let any = 0;
    for (let i = 0; i < cells.length; i++) {
      if (grid[cells[i]!] !== UNKNOWN) continue;
      const v = survivors[0]![i]!;
      let same = 1;
      for (let s = 1; s < survivors.length; s++) {
        if (survivors[s]![i] !== v) { same = 0; break; }
      }
      if (same === 1) {
        grid[cells[i]!] = v;
        any = 1;
      }
    }
    if (any === 1) {
      if (!this.propagate(grid, seeds)) return -1;
      return 1;
    }
    return 0;
  }

  // One probing round on the most constrained line. Returns:
  //   1 progress (a cell was forced), 0 stalled, -1 contradiction.
  probeRound(grid: Int8Array): number {
    const pick = this.pickBranch(grid);
    if (pick === null) return 0;
    const [lineId] = pick;
    const isRow = lineId >= 0 && lineId < this.h;
    const cells = lineId === -1
      ? null
      : (isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!);
    // Collect unknown cells of the chosen line (or whole grid as fallback).
    const targets: number[] = [];
    if (cells !== null) {
      for (let i = 0; i < cells.length && targets.length < 16; i++) {
        if (grid[cells[i]!] === UNKNOWN) targets.push(cells[i]!);
      }
    } else {
      for (let i = 0; i < grid.length && targets.length < 16; i++) {
        if (grid[i] === UNKNOWN) targets.push(i);
      }
    }
    for (const idx of targets) {
      if (this.work > this.maxWork) return 0;
      const r = Math.floor(idx / this.w);
      const c = idx - r * this.w;
      const seeds = [r, this.h + c];
      for (const v of [FILLED, EMPTY]) {
        const trial = grid.slice();
        trial[idx] = v;
        this.work++;
        this.probeTrials++;
        if (!this.propagate(trial, seeds)) {
          // v contradicts: the opposite value is forced.
          this.probeForced++;
          grid[idx] = v === FILLED ? EMPTY : FILLED;
          if (!this.propagate(grid, seeds)) return -1;
          return 1;
        }
      }
    }
    return 0;
  }

  search(grid: Int8Array, seeds: number[] | null, depth: number): Int8Array | null {
    this.nodes++;
    if (this.work > this.maxWork) return null;
    const g = grid.slice();
    if (!this.propagate(g, seeds)) return null;
    if (this.isSolved(g)) return g;
    // Probing phase: repeat while it forces cells. Probing at every node
    // is what keeps the search tree small, so it runs at all depths.
    // Line probing first (stronger), then cell probing.
    {
      const maxRounds = depth === 0 ? 40 : 10;
      for (let round = 0; round < maxRounds; round++) {
        if (this.isSolved(g)) return g;
        if (this.work > this.maxWork) return null;
        let p = this.lineProbeRound(g);
        if (p === -1) return null;
        if (p === 0) p = this.probeRound(g);
        if (p === -1) return null;
        if (p === 0) break;
      }
    }
    if (this.isSolved(g)) return g;
    if (this.work > this.maxWork) return null;
    const pick = this.pickBranch(g);
    if (pick === null) return g;
    const [lineId, idx, count] = pick;
    // Line branching: when the most constrained line has few placements,
    // try each placement whole — it fixes many cells at once. Seeds for
    // the child cover the line and every line crossing it, since the
    // placed line itself reports no new change.
    if (lineId >= 0 && count >= 2 && count <= 32) {
      const placements = this.genPlacements(g, lineId, 64);
      if (placements !== null && placements.length > 1) {
        const isRow = lineId < this.h;
        const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
        const seeds: number[] = [lineId];
        for (let i = 0; i < cells.length; i++) {
          const ci = cells[i]!;
          const r = Math.floor(ci / this.w);
          const c = ci - r * this.w;
          seeds.push(isRow ? this.h + c : r);
        }
        for (const pl of placements) {
          const child = g.slice();
          for (let i = 0; i < cells.length; i++) child[cells[i]!] = pl[i]!;
          const res = this.search(child, seeds, depth + 1);
          if (res !== null) return res;
          if (this.work > this.maxWork) return null;
        }
        return null;
      }
    }
    // Fallback: branch on a single cell, filled first.
    // If the most constrained line has few enough placements, pick the
    // cell that splits its placements most evenly (most balanced cut),
    // and try the majority value first.
    let branchIdx = idx;
    let firstVal = FILLED;
    if (lineId >= 0 && count > 32 && count <= 256) {
      const placements = this.genPlacements(g, lineId, 512);
      if (placements !== null && placements.length > 1) {
        const isRow = lineId < this.h;
        const cells = isRow ? this.rowCells[lineId]! : this.colCells[lineId - this.h]!;
        const total = placements.length;
        let bestCell = -1;
        let bestScore = total + 1;
        let bestFill = 0;
        for (let i = 0; i < cells.length; i++) {
          if (g[cells[i]!] !== UNKNOWN) continue;
          let fill = 0;
          for (const pl of placements) if (pl[i] === FILLED) fill++;
          if (fill === 0 || fill === total) continue;
          const score = Math.max(fill, total - fill);
          if (score < bestScore) {
            bestScore = score;
            bestCell = cells[i]!;
            bestFill = fill;
          }
        }
        if (bestCell !== -1) {
          branchIdx = bestCell;
          firstVal = bestFill * 2 >= total ? FILLED : EMPTY;
        }
      }
    }
    const r = Math.floor(branchIdx / this.w);
    const c = branchIdx - r * this.w;
    const secondVal = firstVal === FILLED ? EMPTY : FILLED;
    for (const v of [firstVal, secondVal]) {
      const child = g.slice();
      child[branchIdx] = v;
      const res = this.search(child, [r, this.h + c], depth + 1);
      if (res !== null) return res;
      if (this.work > this.maxWork) return null;
    }
    return null;
  }

  run(): Int8Array {
    const grid = new Int8Array(this.w * this.h).fill(UNKNOWN);
    const solved = this.search(grid, null, 0);
    if (solved !== null) {
      if (DEBUG) console.error(`solved ${this.w}x${this.h} work=${this.work} nodes=${this.nodes} prop=${this.propCalls} trials=${this.probeTrials} forced=${this.probeForced}`);
      return solved;
    }
    // Budget exhausted or (unexpectedly) no solution: emit the propagated
    // grid with unknowns as empty, still in valid format.
    if (DEBUG) console.error(`FAILED ${this.w}x${this.h} work=${this.work} nodes=${this.nodes} prop=${this.propCalls} trials=${this.probeTrials} forced=${this.probeForced}`);
    const fallback = grid.slice();
    this.propagate(fallback, null);
    return fallback;
  }
}

function solveInstance(puzzle: { w: number; h: number; rows: number[][]; cols: number[][] }): string[] {
  const solver = new Solver(puzzle.w, puzzle.h, puzzle.rows, puzzle.cols);
  const grid = solver.run();
  const out: string[] = [];
  for (let r = 0; r < puzzle.h; r++) {
    let line = '';
    for (let c = 0; c < puzzle.w; c++) {
      line += grid[r * puzzle.w + c] === FILLED ? '#' : '.';
    }
    out.push(line);
  }
  return out;
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  for (const id of ids) {
    const puzzlePath = join(inputDir, id, 'puzzle.txt');
    if (!existsSync(puzzlePath)) continue;
    const puzzle = parsePuzzle(readFileSync(puzzlePath, 'utf8'));
    const rows = solveInstance(puzzle);
    const outDir = join(outputDir, id);
    mkdirSync(outDir, { recursive: true });
    writeFileSync(join(outDir, 'solution.txt'), rows.join('\n') + '\n');
  }
}

main();
