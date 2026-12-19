# A standalone proof for E = 624

[Coverage624.lean](Coverage624.lean) checks one of the ten large grids in the [proof of A393032](../README.md) from start to finish. It constructs the tables, verifies all 16,384 cube choices and proves a result about sums of powers. The file requires only Lean 4.33.1 and its standard library. It contains no imported tables, external schedule or assumptions about computations done elsewhere.

| Source bytes | Local elapsed time | Peak memory | Lean threads |
|---:|---:|---:|---:|
| 394,341 | 582.73 seconds | 5,417 MiB | 1 |

## What it proves

For every odd integer $a$ from $2^{45}+2^{38}$ through $2^{47}-1$, we can write

$$a=z^3+d+32768m,$$

where $3\le z\le32769$. The coefficient $m$ is the sum of $\lfloor y^4/16\rfloor$ for some odd $1\le y\le511$ and the following choices. For each $i$ from 1 through 16, take zero or a single $2^j$ with $0\le j\le31$ and $i$ dividing $624+j$. The offset $d$ determines which choices are available.

| Offset | Additional restriction |
|---:|---|
| 2,048 | None |
| 2,112 | Choose zero at position 15 |
| 2,176 | Choose zero at position 14 |

The final theorem `plain624` states this using explicit lists and natural numbers. The groups in the file can be read directly in `m0` through `m16`. Group `m0` contains the fourth powers after division and rounding down. The other groups include the option zero.

## How the calculation fits in one file

The original calculation uses five columns. Two require even fourth-power multipliers. We found that the three odd columns suffice together. They differ only at positions 14 and 15. We first compute the sums using the common groups in an order that keeps the intermediate tables small. We then apply the last two positions separately for each column. Lean proves that reordering the groups preserves the permitted sums.

Each table spans 2³² positions split into 128 blocks. The proof uses masks of possible exceptions. For each block, Lean checks that a number in the required range is either attainable or flagged by the mask at each period. If the original odd number were missed, all three columns would flag compatible remainders. The cube checks show that the intersection is empty in every case.

| Period selected | Initial cube choices |
|---:|---:|
| 4,194,304 | 15,187 |
| 16,777,217 | 1,181 |
| 16,777,541 | 16 |
| Total | 16,384 |

The two unused columns are assigned masks that allow every remainder. This preserves the exact five-column argument required by the archive's `gridProofs`. The theorem `consolidated624` gives that original `Flexible` conclusion. The theorem `threeOnly` proves that the three active columns suffice for the arithmetic conclusion. The periods here differ from those in the [general input proof](../inputs/README.md), which also leaves its numerical checks as hypotheses.

## Reproduction

From this directory, with Lean 4.33.1 selected, run

```text
lean -s65536 -j1 -DElab.async=false Coverage624.lean
```

The [local record](checks.txt) includes the SHA-256 of the source and the axiom reports. The timing above is from a clean temporary directory. Peak memory is the larger of the sampled Windows peak working set and peak pagefile usage. Both runtime and memory can vary.

From a checkout of the repository, `python check.py` additionally compares the relevant definitions with the archived sources. After building the original archive, `python check.py --high OUTPUT/high --compare-only` checks that the target proposition is definitionally equal to the literal first grid in the original `CompletedGrids.lean`. That comparison uses only the archived definitions and the statement. The full standalone Lean run does not depend on either file.

This proof addresses one grid inside the middle range of A393032. The [original archive](../A393032-Both.zip) remains the reference for the result about all natural numbers. A Left to Solve submission would also need the appropriate reduction, import and target declaration.

Published by bjquinn with OpenAI Codex under [Apache 2.0](../LICENSE). See the [attribution notes](../ATTRIBUTION.md).
