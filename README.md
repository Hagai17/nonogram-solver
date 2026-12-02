# Nonogram Solver

[![badge](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Hagai17/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Hagai17/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Single-file TypeScript solver. Small puzzles: exact line-automaton propagation + DFS. Large puzzles: reinforced belief propagation (row/column factor messages via a weighted counting DP over the line automaton) to a near-solution, then exact DFS repair over the cells in violated lines and the weakly-believed cells, widening in tiers. All budgets are node/sweep counts, never the wall clock, and the only randomness is fixed-seed, so repeated runs write byte-identical answers.
