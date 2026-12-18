# Faster checks for the three slowest grids

The [complete proof](../README.md) uses ten congruence calculations to rule out gaps in a family of sums. These files replace the final calculation in the three cases that originally took over 30 minutes each. The small number E labels an exponent in the construction. Each case covers all 16,384 odd cube choices, including every case in its original schedule.

| E | Original time | New time | Peak MiB | New source bytes | Blocks |
|---:|---:|---:|---:|---:|---:|
| [420](CompleteGrid420.lean) | 30m 52.70s | 25m 46.09s | 3,659 | 308,559 | 2,877 |
| [432](CompleteGrid432.lean) | 30m 10.09s | 22m 07.92s | 3,483 | 287,570 | 2,493 |
| [480](CompleteGrid480.lean) | 34m 32.95s | 20m 59.73s | 4,260 | 329,084 | 2,838 |

Lean 4.33.1 accepted the unchanged combined theorem `gridProofs` with all three replacements and the other seven original results. The combined file itself took 16.50 s. We checked the import paths using `lean --deps`. A separate negative test removed all the intersections for the first root of E = 480. Lean rejected that block.

These are local elapsed times from separate runs. Each new job used one Lean thread. Other jobs ran at the same time. The original three runs totaled 5,735.74 seconds and the new ones totaled 4,133.74 seconds. Peak memory is the higher of the sampled Windows peak working set and peak pagefile usage, in MiB. Timings exclude building the inputs. A different machine may take longer.

## Why fewer comparisons suffice

If a number has no representation, its residue must survive every relevant test. Dropping some of the tests can only enlarge that set of possible exceptions. Once the larger set is empty, the original set must be empty too. [Pruned.lean](Pruned.lean) proves that implication, including the projection to a common divisor. The argument also permits skipping the rotation of a mask when its shift is zero.

The first six bits of each instruction select a rule giving the common divisor, the number of folding steps and a list of period indices. Each following byte selects a subset of the columns for one period. The original 480 replacement uses two bytes per root. [Multi.lean](Multi.lean) takes exactly as many bytes as the rule requires for the other two cases. [Code.lean](Code.lean) computes candidate cube roots by modular powering. The checker independently tests the required cube equations. The integers packed into the proof are hints. Lean checks the resulting intersections with `decide +kernel`, and consecutive blocks prove coverage without omissions.

The new final checks contain their instructions in the source, replacing the earlier separate schedule reader. Their Lean source is larger than the old schedule text alone. The time savings come from doing fewer intersections. The archived input modules still use generated tables, so these replacements alone do not meet the requirements for a single-file Left to Solve submission.

## Using fewer periods at E = 480

[Thin480.lean](Thin480.lean) needs only nine of the seventeen periods. In units of 2²⁰ the nine are 16, 23, 31, 32, 43, 63, 64, 77 and 85. We changed the period choices at 896 roots. The `trimmed` lemma proves that selecting just those nine entries from each of the original eight columns gives valid inputs. The selected bit widths total 434 MiB across eight columns, down from 986 MiB. This measures logical input width. The test still loaded the original compiled inputs to obtain those entries.

The alternate check took 1,452.47 seconds and peaked at 4,239 MiB. Its combined theorem passed in 7.62 seconds. The seventeen-period proof was faster because it could choose a cheaper combination for some roots. Add `--nine` to the grid command below to select the alternative.

## Standalone table calculation

[Primary480.lean](Primary480.lean) can be checked with Lean 4.33.1 and its standard library alone. From this directory run

```text
python recheck.py --plain --output NEW
```

This 460,892-byte test rebuilds one full input table. It starts with the 256 values ⌊y⁴/16⌋ for odd y from 1 through 511. For each i from 1 through 14 add either zero or one power 2ʲ with 0 ≤ j ≤ 31 and i dividing 480 + j. The table has 128 blocks of 2²⁵ bits each. The theorem `originalMenu` proves that every set bit corresponds to a sum from exactly the first menu of the archived E = 480, offset 2,048 column. The companion theorem `smallRange` proves coverage from 2²² through 2²⁹ − 1 outside an explicit list of 42 possible exceptions. It does not claim those 42 are exceptions to the original conjecture.

The proof adds groups with many zero blocks early, when it can retain only a few nonzero results. Each stored value is computed by standard Lean simplification and checked against the block formula by the kernel. A permutation argument then restores the menu order. Reordering this finite calculation leaves the output representations subject to the same base and exponent order as before. On the original test it took 276.45 seconds and peaked at 4,725 MiB without exporting an object file. This is one menu. The original proof also uses another menu in that column, other columns and a projection step.

## Recheck with the original inputs

Use the complete archive linked in the [main README](../README.md). In a Lean 4.33.1 environment, use the original build instructions to obtain the directory `OUTPUT/high`. The `grids` group builds the ten grid results and their inputs. To run the replacements in a new directory, use

```text
lake env python recheck.py --high OUTPUT/high --output NEW
```

The script compiles the three common files and the three replacement proofs, then recompiles the archive's generated `CompletedGrids.lean` against them. It puts the new directory first in the Lean search path and keeps the original build intact. The four theorem reports must list exactly `propext`, `Classical.choice` and `Quot.sound`. The all-integer theorem in the reference archive retains its original build. We have checked these replacements through the combined grid theorem.

Published by bjquinn with OpenAI Codex. See [attribution](../ATTRIBUTION.md) and [Apache 2.0 license](../LICENSE).
