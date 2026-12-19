# Two standalone column proofs for E = 480

The [complete proof](../README.md) rules out larger integers with exactly five representations. In one hard part of that argument we take an odd number, choose a cube and reduce the remaining question to a coefficient m between 2²² and 2³² − 1. Each column describes ways to make that coefficient after a particular offset. The [grid check](../grids/README.md) combines eight columns for E = 480. Here we replace the first two inputs to that calculation.

The two files below need only Lean 4.33.1 and its standard library. Each checks the entire coefficient range, including all 4,290,772,992 integers from 4,194,304 through 4,294,967,295. They do so by manipulating blocks of bits. An exception to one column is an intermediate value to be tested with other columns. It says nothing by itself about the number of representations of the original integer.

| File | Offset | Source bytes | Local time | Peak MiB |
|---|---:|---:|---:|---:|
| [UniversalFirst.lean](UniversalFirst.lean) | 2,048 | 317,930 | 709.23 s | 5,293 |
| [UniversalSecond.lean](UniversalSecond.lean) | 4,096 | 237,198 | 469.84 s | 4,508 |

## What each file proves

A menu is a finite list of groups. Choose one number from each group and add them. Both columns share thirteen groups. In group i choose zero or a single power 2ʲ with 0 ≤ j ≤ 31 and i dividing 480 + j. Here i runs from 1 to 13. In addition choose one of the following.

* For offset 2,048 use ⌊y⁴/16⌋ for odd y from 1 to 511 and add zero, 1,024 or 16,777,216. The second menu for this offset allows y⁴/16 for even y from 2 to 510 and adds zero.
* For offset 4,096 use ⌊y⁴/16⌋ for odd y from 1 to 511 and add zero.

The definitions `first` and `second` give the actual ordered lists used in the archive. The shorter computation adds the groups in a different order. Lean checks the permutations, which preserve the sums. The first file computes the shared part of its two menus once. It joins the two alternatives before applying the remaining common choices.

The tables divide the 32-bit space into 128 blocks of 2²⁵ bits. The files compute candidate blocks by ordinary Lean simplification. The kernel tests those blocks against the allowed shifts. The last group is used directly to calculate the missing positions. Neither standalone file includes a list of exceptions.

The final theorems `firstColumn` and `secondColumn` work for **every modulus p ≥ 2²⁴**. Either the coefficient can be made by the column, or the mask `merge p 128` marks its residue modulo p. To see why the projection works, let a block start at residue s and let i be an offset in it. Then s < p and i < 2²⁵ ≤ 2p. Thus s + i < 3p. The three shifts in `addBlock` account for subtracting zero, one or two copies of p. This proof avoids storing each projected table separately.

## Recheck

From this directory use

```text
python check.py
```

Pass `--only first` or `--only second` for a single check. The script invokes Lean in new temporary directories. It uses one thread, reports the SHA-256 of the source and checks the axiom reports. Timings are separate local Windows runs. Other jobs ran concurrently. The memory measurements use the larger of the peak working set and peak pagefile usage. Your results may differ.

To repeat an additional equality test run `python check.py --compare-list`. This extracts the compact candidate data from the optional first-column file and checks all 128 blocks against the calculation from powers alone. The lists agree at every position. The test took 716.39 seconds and peaked at 5,295 MiB. The supplementary [check record](checks.txt) includes the source hashes and theorem reports.

## Compatibility with the existing grid proof

The optional [first](FirstColumn480.lean) and [second](SecondColumn480.lean) files produce explicit values for all 17 periods used in the archive. These versions are for comparison and can use more memory. The first includes a compact list of candidates, and the second derives the candidate blocks from the allowed powers. The original files in [the archive](../README.md) are unchanged.

To compare the masks after building the archive, supply the existing directory `OUTPUT/high` to the checker.

```text
lake env python check.py --high OUTPUT/high
```

The checker imports the archived column solely for comparison. It uses the module format and a separate namespace for the replacement, then asks the Lean kernel to check equality of the two lists of 17 integers. Both comparisons passed. The output contains a separate axiom report for the equality. The optional comparisons took 740.27 and 625.53 seconds respectively and reached approximately 6,692 and 6,821 MiB. The latter exceeds 7 GB in decimal units. Use the standalone files above for lower peak memory.

This supplement covers two of the eight columns in one of ten grids. It does not rerun the all-integer proof or establish acceptance by Left to Solve.

Published by bjquinn with OpenAI Codex under [Apache 2.0](../LICENSE). See the [attribution notes](../ATTRIBUTION.md).
