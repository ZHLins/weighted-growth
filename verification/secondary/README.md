# Additional replay using Lean4Lean

Start in the repository root with the pinned Lean 4.36.0 environment and dependencies. Use fresh output directories. The standard run must retain the three newly compiled objects. Reuse its result directory if this step has already succeeded.

~~~console
lake env python3 -B verification/native.py native-results --keep-olean
lake exe cache get Batteries.Data.UnionFind.Basic Batteries.Tactic.OpenPrivate Batteries.Data.List.Basic
lake env python3 -B verification/secondary/recheck.py native-results --output secondary-results
~~~

On Windows, substitute python for python3 as needed. Only use objects from a trusted local build. The second command supplies the additional Batteries imports when the initial cache download was selective. Both passes must use the same native compiler.

The last command downloads the 18 source files required by [Lean4Lean.Replay](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436). To use a local checkout instead, append `--source /path/to/lean4lean`. The script checks the locked SHA-256 values before compilation. The upstream files must retain their original LF bytes. No source modification is applied.

The joint probe reads the two project objects as data. The historical probe reads the historical object in a separate process. Each imports the corresponding libraries at trust level zero and tests acceptance of a proof of True and rejection of Nat.zero at the same target. The probes reject a skipped theorem, an extra primitive or a proof placeholder in a replayed declaration. They compare level parameters, types and bodies after replay. The Python driver compares the full name and kind lists, including skipped entries, against both the first run's kernel log and its TSV table.

The result directory contains the two raw logs, source and input digests, compiler version and summary. The checks share the library artifacts, object loader and runtime. [Lean4Lean's authors](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/README.md) describe its derivation from the C++ implementation. These checks address the recorded formal terms. They cannot establish whether a mathematical statement was translated faithfully.
