# Sharing repeated steps in the upper bound

The twelve `BandBlock` files supply 28 links in the proof for large integers. The original certificate writes out a list of steps for each case. For example, row 20 has 16,650 occurrences of just 239 different steps. Most of those steps also occur in the same order in many lists.

The shorter certificate defines a function for each individual step that prepends it to a list. It then looks for adjacent pairs of functions that occur together at least six times, defines their composition once, and repeats. This preserves the order and multiplicity of every step. The threshold of six here is a file-size heuristic. It is independent of the number of representations. The original Lean theorems still use `decide +kernel` to check the resulting lists.

| Measure for these 12 modules | Original | Shared |
|---|---:|---:|
| Lean source bytes | 21,003,799 | 1,414,596 |
| Largest Lean source in bytes | 2,473,824 | 143,702 |
| Sum of local check times | 855.43 s | 192.39 s |

The timings come from separate serial runs on the same computer and depend on cache state and load. They exclude the prerequisite modules and the joining module. These figures apply only to this part of the upper proof.

## Check the rewrite

From the repository root, run `python compact/audit.py` with Python 3.11 or newer and assertions enabled. The script reconstructs the steps, checks their expansion and compares the generated files byte for byte against the twelve compact sources. It reads the original archive without modifying it.

The [Lean reports](audit.txt) cover the replacement modules and the first unchanged module that consumes them, `A393032Bands`. The local test reused compiled prerequisites and rechecked the twelve new files and that joining module. The [original archive](../A393032-Both.zip) remains the reference for the complete result. No downstream rebuild of the full proof with these substitutions is claimed.

To repeat this part from source, run the following in a built Lean and Mathlib 4.33.1 project. Use a new output directory. The script gets the 21 prerequisites and the joining module directly from the archive, puts the output directory first on Lean's search path, and builds 34 modules in dependency order.

~~~text
lake env python /path/to/oeis-a393032/compact/build.py /path/to/new-output
~~~

These modules import local prerequisites. Further work is required to express this part as independent submissions under the ordinary Left to Solve rules.
