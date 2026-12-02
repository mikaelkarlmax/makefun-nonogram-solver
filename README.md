# makefun-nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/mikaelkarlmax/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/mikaelkarlmax/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver for make.fun's
nonogram-solver-01-run-20261202 bounty. One run answers all 10 instances
of a set in a single `node main.ts` invocation.

## How it works

- **Exact line solver (DP):** for every row and column, a forward/backward
  dynamic program over the block clues computes, for each cell, whether it
  can be filled or empty in *any* placement consistent with the cells
  already known. Cells forced in all placements are fixed; a line with no
  valid placement is a contradiction. Propagation runs on a worklist, so
  only lines touched by a new fact are re-solved.
- **Probing:** after propagation stalls, the solver tries both values of
  each unknown cell of the most constrained line; a value that leads to a
  contradiction forces the opposite value.
- **Deterministic backtracking:** if probing stalls, it branches on a cell
  of the line with the fewest remaining placements (filled first), with a
  fixed order and a work budget scaled by puzzle size — never by the wall
  clock, so two runs write byte-identical output.

Every puzzle in the generator's sets has a planted solution, and any grid
satisfying all clues scores full points, so the search stops at the first
valid grid it finds.

## Local run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `<input>/<id>/puzzle.txt` and writes
`<output>/<id>/solution.txt` (`#` / `.`, one line per row). It never
deletes the output directory itself and never reads the clock, so its
output is fully deterministic.
