# The last number with five representations by powers is 2,879

[OEIS A393032](https://oeis.org/A393032) asks whether the sequence ends at 2,879. The Lean proof in this repository gives an affirmative answer, determines every term, and resolves the analogous question for six representations.

| Representations | First term | Last term | Number of terms | Complete list |
|---|---:|---:|---:|---|
| Exactly five | 108 | 2,879 | 125 | [Five](Terms.txt) |
| Exactly six | 81 | 2,447 | 103 | [Six](TermsSix.txt) |

**Every integer greater than 2,447 except 2,879 has at least seven representations.** The [joint theorem](BothAnswers393032.lean) also proves the original five-way statement separately. Its [local Lean report](BothAnswers393032.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.

## What counts as a representation?

Write the number as a sum of powers with strictly increasing positive integer bases and strictly decreasing integer exponents, all at least two. A leading 1 takes the smallest possible exponent, which is two for a singleton. The list must be nonempty. For example, one of the five representations of 2,879 is $3^6 + 5^3 + 45^2$. Different lists count separately.

## How the proof works

The calculation for small numbers counts the possible lists exactly. For larger numbers it suffices to construct more lists than the specified count. Over a large middle range, we choose six different exponents on base 3. We match binary digits using other small bases, approximate the remaining target with a square and a cube, and check finite tables of the remaining possibilities. The construction covers 114 overlapping intervals. A separate theorem treats every number from $10 \cdot 2^{942}$ onward. The [five-way proof](Final393032.lean) supplies all 52 inputs to the main implication.

To obtain a seventh list in the middle range, increase the target by an allowed power of 3, find a representation containing that power, and remove it. The resulting list has no base 3 and differs from all six original lists. The proof verifies that the intervals still overlap when shortened to allow this shift, and handles the two ends separately.

## Source and checks

[Download the complete source archive](A393032-Both.zip) and start with **BothGuide.md** inside it. See **ModuleGuide.md** for the five-way proof and **LastTerm.md** for the mathematical argument. Earlier working notes in the archive describe intermediate results. The Lean files displayed here are copies for inspection. Their dependencies and the scripts to build them are in the archive.

The archive SHA-256 is `982c6d3a6cc26160222b91562a1aa06109763e391ce92f33106ca8e8dd3bba41`.

1. Run `python verify.py` with 64-bit Python 3.11 or later. It checks all 9,740 manifest entries, matches the displayed files and independently enumerates the representations through 2,879. This is a quick check of the small cases.
2. With Lean and Mathlib 4.33.1 available, run `lake env lean /path/to/First125.lean` in a built Mathlib project to check the initial five-way list in Lean.
3. For the all-integer results, unpack the archive in a new directory. Use the instructions in **BothGuide.md**. Run the following commands in order from a built Mathlib project. Replace `SOURCE` with the absolute path to the extracted scripts and `OUTPUT` with the same fresh directory outside the archive throughout. Keep Python assertions enabled.

```text
lake env python SOURCE/buildLast393032.py OUTPUT all
lake env python SOURCE/sixAfter393032.py OUTPUT
lake env python SOURCE/lowerSix393032.py OUTPUT
lake env python SOURCE/classify393032.py OUTPUT
lake env python SOURCE/sevenAbove393032.py OUTPUT
lake env python SOURCE/proofD6393032.py OUTPUT
```

Allow a day or more, about 160 GB of free disk space and at least 8 GiB of RAM available to Lean, in addition to system needs. Scripts generate witnesses and Lean code, including temporary modules. The Lean kernel checks the proof terms. The full local build was staged and resumable. We rechecked the archive, selected builds and final modules. An independent full rebuild and external review are welcome. This release makes no claim of acceptance by Left to Solve.

## Smaller upper-bound certificates

The [optional compact version](compact/README.md) shares repeated steps in twelve tables. Lean checked all 28 links and the unchanged module that combines them. The complete archive above retains the original proof.

## Faster grid checks

The [optional grid supplement](grids/README.md) brings the three slowest final grid calculations below 26 minutes each in local Lean runs with prebuilt inputs. It also includes a [standalone table proof](grids/Primary480.lean) that uses only the Lean standard library. The original archive remains unchanged.

## Standalone calculations for two columns

The [column proofs](columns/README.md) use only the Lean standard library. They compute the missing positions directly from the allowed powers for the first two columns of the E = 480 grid and prove a projection formula for every modulus of at least 2²⁴. Separate checks matched all 34 concrete masks in those two archived columns.

## One rule for the inputs to all ten grids

The [input proof](inputs/README.md) specifies all 684 projected masks across 56 columns and proves exactly which residues they contain. A 36,775-byte Lean file gives the general argument and the concrete lists of powers. It leaves the ten numerical grid checks as explicit hypotheses. The [original archive](A393032-Both.zip) contains the completed proof.

## A complete standalone grid

The [E = 624 calculation](grid624/README.md) now fits in one Lean file using only the standard library. It builds the tables from the allowed powers, checks all 16,384 cube choices, and proves both the original grid statement and a stronger result using just three of the five columns. The local check took 582.73 seconds and peaked at 5,417 MiB. This covers one of the ten large grids.

## Credit and provenance

Published by [bjquinn](https://github.com/bjquinn) with substantial AI assistance from OpenAI Codex. Alberto Zanoni posed the conjecture and compiled [tables of DE-numbers](https://de-numbers-3.jimdosite.com/duplicates/). JeremyDevs supplied the [Left to Solve Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a393032.lean). Its definitions and five-way target were compared with Git blob `af7b20d2ff695fdb21229984cb7479cadcead497`. The upper proof adapts work by Ruiyi Zhang. See the [attribution and change notes](ATTRIBUTION.md) for the sources and the credits for the earlier replay tool. Distributed under the [Apache License 2.0](LICENSE).
