# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/cvMai/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/cvMai/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for the make.fun bounty "Build the best nonogram solver, 2 December 2026". It answers a set of 10 puzzles in one run: exact line solving by dynamic programming over block placements, probing to a fixed point, and depth-first search branching on the most constrained line, with per-puzzle line-solve caching. All budgets are counted in work (line solves), never in wall-clock time, so repeated runs write identical answers.

Run it the way the grader does:

    node main.ts

with the puzzle set under /input (or $MAKEFUN_INPUT_DIR) and answers written under /output (or $MAKEFUN_OUTPUT_DIR), one solution.txt per instance.
