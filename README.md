# Nonogram solver

Deterministic Node 22 nonogram solver, built from scratch with Node
built-ins only.

## How it works

Three complementary engines run in budgeted passes, smallest puzzles
first, so every instance gets attempts and output is byte-identical
across runs (fixed work budgets, no wall-clock cutoffs):

- **Bitset line propagation + probing DFS.** Each row/column clue is
  compiled to a block automaton; forward/backward DP over state bitsets
  determines every cell forced by that line, or detects a contradiction.
  Forced cells enqueue the crossing lines to a fixed point. Probing
  tests unknown cells both ways, and depth-first search branches on
  cells in nearly-decided lines.
- **Belief-propagation decimation.** Row/column factors exchange
  messages computed exactly with the same automaton DP; the most
  strongly biased cells are fixed in batches, interleaved with line
  propagation. This handles under-constrained puzzles where line
  propagation alone forces almost nothing.
- **CDCL with theory propagation.** A SAT solver over cell variables
  (VSIDS, phase saving, Luby restarts, watched literals) where the line
  automaton acts as a theory propagator: forced cells and contradictions
  generate explanation clauses (lazy clause generation), with greedy
  explanation minimization during conflict analysis. It also finishes
  partial assignments produced by belief propagation, guided by BP
  beliefs for phase and activity.

Unsolved instances still get a correctly sized best-effort grid.

## I/O

Reads instance directories under `MAKEFUN_INPUT_DIR` (default `/input`),
each containing `puzzle.txt` (first line `width height`, then row clues,
then column clues). The parser tolerates space/comma separated clues,
empty clues written as blank/`0`/`-`, optional leading clue counts, and
section labels or blank separators. Writes
`MAKEFUN_OUTPUT_DIR` (default `/output`) `/<id>/solution.txt` with rows
of `#` and `.`.
