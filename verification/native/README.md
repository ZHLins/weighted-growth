# Native Lean verification

The native Windows build used Lean and Mathlib 4.36.0. The [run summary](run-summary.json) reports each replay separately. WeightedGrowth is included in the joint replay. History is compiled separately under the same staging name. The counts are not additive.

| Scope | Declarations | Replayed | Theorems | Axiom reports |
|---|---:|---:|---:|---:|
| WeightedGrowth | 7,871 | 7,720 | 4,851 | 2,981 |
| WeightedGrowth and Further | 8,230 | 8,072 | 5,098 | 3,024 |
| History | 1,815 | 1,786 | 1,068 | 46 |

Of the 3,024 joint reports, 660 use no axioms. The others list subsets of propext, Classical.choice and Quot.sound. The [selected reports](main-axioms.txt) cover 78 dependency roots. The 158 excluded joint declarations comprise 22 unsafe and 136 partial non-theorems. None of the 41,911 distinct project references from checked declarations points to an excluded one. These counts include compiler-generated declarations.

The [object hashes](objects.sha256) identify the objects checked by the [secondary replay](../secondary/README.md). The WebAssembly and native objects can have different hashes. Their declaration names and kinds, reference sets, printed statements and axiom reports agree. Run `python3 -B verification/native/audit_records.py` from the project root to compare the saved evidence.

### Rebuild and replay

After fetching the pinned dependencies and checking their revisions, run these commands from the project root with Python 3.11 or later. On Windows installations where the interpreter is named `python`, substitute that command for `python3`.

~~~console
python3 -B verification/lockcheck.py --installed
lake env python3 -B verification/native.py native-results --keep-olean
~~~

Choose an unused output directory. The runner checks the source digests, compiles the three files, runs three trust-zero replay probes, checks the principal statement output and compares all five rational scan examples. The joint probe reads both project objects as data. History uses a separate temporary directory under the staging name WeightedGrowth. Probes trust the imported libraries. A successful run does not certify the translation of the paper into Lean.

The directory contains the complete process outputs, probe sources, object digests, declaration lists, dependency counts and `summary.json`. Omit `--keep-olean` to discard temporary objects. With this option, `objects/joint` contains WeightedGrowth.olean and Further.olean. The separate historical object is `objects/History/WeightedGrowth.olean`.

- Exit 0 means the checks and archive comparisons passed.
- Exit 1 indicates a failed check or process. Consult the last output file for the full diagnostic.
- Exit 2 after all checks indicates a compiler version or archive difference. Inspect `summary.json` and any `.diff` files. A change in generated names can affect many reference edges. The runner reports these changes without equating them with a failed proof. Invalid command syntax also returns 2 before any check runs.
