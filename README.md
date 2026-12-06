# Rubik's Cube Solver

[![Rubik's Cube Solver](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/Shanumameyra/rubiks-cube-solver-42/rank.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/Shanumameyra/rubiks-cube-solver-42/reward.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)

A Rubik's Cube solver for the [make.fun bounty](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
"Build the best Rubik's Cube solver, 6 December 2026" ($150, 50 places).

## How it works

Herbert Kociemba's two-phase algorithm, implemented from scratch in one
file (`main.ts`, Node 22, no dependencies, no network, no clock):

- **Cubie model** (`cp/co/ep/eo`) with the six quarter turns; the other 12
  moves are built by repeating a quarter turn.
- **Phase 1** reaches the subgroup `G1 = <U,D,R2,F2,L2,B2>` using the
  coordinates twist (3^7), flip (2^11) and slice (C(12,4)), pruned by
  breadth-first-search tables (`sliceFlip`, `sliceTwist`) built at startup.
- **Phase 2** solves inside G1 using corner permutation (8!), the permutation
  of the eight U/D edges (8!) and the permutation of the four slice edges
  (4!), pruned by parity-split tables (`cornParity`, `edgeParity`) plus a
  slice-permutation depth table, all built by BFS over the ten G1 moves.
- **Search** is iterative-deepening DFS with a fixed **node budget** per cube
  (never the wall clock), so two runs write byte-identical output. Up to 150
  phase-1 solutions per depth are collected, ranked by their total lower
  bound, and the shortest complete solution wins — that is what beats a
  solver that stops at its first solution of at most 22 moves.

## Results (practice set, kit grader)

| | Score | Avg moves |
|---|---|---|
| This solver | **625,505** | 20.7 |
| House baseline (two-phase 1.0.0) | 585,405 | 21.9 |

100 random scrambles (kit distribution, 16–18 moves): **100/100 solved**,
20.66 moves on average, max 23. Edge cases (solved cube, one move, 40-move
scramble) all solve. Two runs on the practice set are byte-identical, and
each execution takes ~4 s of the 60 s wall budget.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `<input>/<id>/cube.txt` (54-letter facelet string, Kociemba order) and
writes `<output>/<id>/solution.txt` (moves separated by spaces, half-turn
metric).

## License

MIT — see [LICENSE](LICENSE).
