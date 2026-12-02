# Nonogram solver

A deterministic nonogram (paint-by-numbers) solver written for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty.

## What it does

`main.ts` (Node 22, no dependencies) reads `/input/<id>/puzzle.txt` for the
ten instances of a set and writes `/output/<id>/solution.txt` for each: one
line per row, `#` for a filled cell and `.` for an empty one.

## How it solves

1. **Exact line solving.** For every row and column, a forward/backward
   dynamic program over the block clues computes, for each cell, whether it
   can be empty and whether it can be filled in some completion consistent
   with the cells already decided. Cells forced one way in every completion
   are decided. Lines are re-solved from a queue until a fixed point.
2. **Probing.** When propagation stalls, each unknown cell of the most
   constrained lines is tried both ways; a value that contradicts the clues
   rules itself out and the cell is fixed to the other value.
3. **Backtracking.** If probing stalls too, depth-first search over the same
   propagation branches on the first unknown cell of the most constrained
   line.

The program is deterministic by construction: it never reads the clock,
uses no randomness and takes no environment input, so two runs write
byte-identical outputs. Work is bounded by counted line solves, never by
time, and the 60-second budget for the whole set is split across the ten
puzzles in equal shares, smallest first, with unspent work rolling on to
the harder ones. A puzzle left unsolved when its budget runs out is still answered
with a well-formed grid (unknown cells written `.`), so every instance is
always answered.

## Local run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT. The `LICENSE` file is the kit starter's MIT license.
