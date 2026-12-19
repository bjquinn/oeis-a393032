# One formula for the inputs to all ten grids

[AllInputs.lean](AllInputs.lean) proves how to construct the input tables for ten congruence calculations in the [A393032 proof](../README.md). It uses only Lean 4.33.1 and its standard library. The file is 36,775 bytes and took 1.91 seconds to check in one local run, with a peak of 893 MiB.

**The file proves that the formula is correct.** It never needs to evaluate all the large integers that the formula describes. The ten final numerical checks remain explicit hypotheses of `sufficient`. The timings here exclude those checks. The original archive still supplies the complete proof for all integers.

## What is in a table?

Choose one number from each group in a list and add them. The table records the sums you can make. In a grid column we have two such lists for the same offset, sometimes identical. Suppose neither list can make a number between 2²² and 2³² − 1. Record that number's remainder for each of the column's periods. Each resulting set of remainders is stored as the bits of a single integer called a mask.

* `sound` and `complete` show that a bit in the table of sums is set exactly when a choice of summands gives that number. A shift can cross a block boundary. The proof handles both possible source blocks.
* `exactGaps` takes the union of the two tables and removes values below the cutoff. For the remaining gaps, `exactSpin` shows how to handle a block that wraps around the period up to twice.
* `exactResidues` proves that a bit in the final mask is set if and only if an actual gap has that remainder. The period must be positive and at least half the block width. The product of the block width and block count must be 2³².
* `independent` shows that changing the block width under those conditions preserves the result. `least` shows that every mask meeting the archive's specification must contain all these bits. Thus any implementation can use a larger set of candidates if it can still rule them out in the numerical checks.
* `allSupplied` proves the input requirement for all ten grids. The 56 columns share 63 distinct lists of summands. `sufficient` shows that ten successful numerical checks on these inputs would imply the precise conclusion used by the next part of the proof.

| E | Columns | Periods | Masks |
|---:|---:|---:|---:|
| 624 | 5 | 4 | 20 |
| 768 | 4 | 9 | 36 |
| 696 | 7 | 8 | 56 |
| 396 | 5 | 14 | 70 |
| 456 | 5 | 10 | 50 |
| 504 | 5 | 11 | 55 |
| 468 | 5 | 15 | 75 |
| 420 | 6 | 16 | 96 |
| 432 | 6 | 15 | 90 |
| 480 | 8 | 17 | 136 |
| Total | 56 | | 684 |

## Reproduce the checks

Run `lean -j1 -s65536 -DElab.async=false AllInputs.lean` in this directory. The theorem reports list only `propext`, `Classical.choice` and `Quot.sound`. With the repository present, `python check.py` also compares the periods and offsets with the original archive.

For an additional compatibility check, build the archive following the [main instructions](../README.md). Supply the directory containing `Flex393032.olean` and the generated `CompletedGrids.lean`.

```text
python check.py --high OUTPUT/high --negative
```

The script replaces the local definitions with an import of the archived definitions, and replaces the compact conclusion with the full statement from `CompletedGrids.lean`. It leaves out the original proof. Lean checked the resulting implication. When we deliberately changed the first offset from 2,048 to 2,049, Lean rejected the mismatch. The [test record](checks.txt) includes the source hashes and all seven axiom reports.

The [two-column calculation](../columns/README.md) separately compares 34 concrete masks at E = 480. This general proof does not claim a new numerical comparison of all 684 masks. A remaining challenge is evaluating and combining them within the single-file limits at Left to Solve.

Published by bjquinn with OpenAI Codex under [Apache 2.0](../LICENSE). See the [attribution notes](../ATTRIBUTION.md).
