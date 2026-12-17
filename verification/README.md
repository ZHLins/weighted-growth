# Rechecking the formal statements

The [native records](native/README.md) and [Lean4Lean results](secondary/README.md) supplement the WebAssembly records described below. The two standalone inputs are ../lean/WeightedGrowth.lean and ../lean/History.lean. Both were checked with Lean 4.36.0, Mathlib 4.36.0 and a WebAssembly runtime, with compatibility overrides disabled and trust level zero. The runner used Node.js 24.22.3. It exported each source in its own temporary directory under the same module name WeightedGrowth. This accounts for the module name in the History run. The input SHA-256 values distinguish the sources. In the main run summary the staging filename in the digest line is normalized to the distributed filename. The file bytes and module name are unchanged.

The additional input ../lean/Further.lean imports WeightedGrowth. The joint directory contains the exact [checker input](joint/KernelCheck.lean). A fresh process reads both compiled objects as data without importing either project module. The unchanged base object was checked against its earlier SHA-256. The joint replay uses the union of library imports. The counts below refer to declarations relative to that library environment.

## Read the evidence

The standalone and joint directories contain the following records. The joint directory adds extension.txt with the direct output of Further.lean.

| File | Meaning |
|---|---|
| source.sha256 | Digest of the checked input |
| run.txt | Selected lines from driver output including calibration and counts |
| axioms.txt | Complete source check output, including all requested axiom reports and printed statements |
| kernel.txt | Output from the fresh kernel process, including the declaration ledger and reference edges |
| replayed.tsv | Sorted ledger including both replayed and skipped entries |
| skipped.tsv | Entries outside replay, all non-theorems |
| dependencies.tsv | Project declarations reachable from each selected theorem, including that theorem |
| paths.txt | Selected reference paths in the main and joint checks |

T denotes a replayed theorem and D another replayed declaration. U denotes an unsafe non-theorem. P denotes a partial non-theorem without the unsafe flag. E records an ordered project reference. For example, the record after E followed by a vertical bar contains a source name and a target name separated by a tab. References come from types, bodies including opaque bodies where present, inductive metadata, constructors and recursor rules. Repetitions are removed for counting. Imported targets are excluded. The ledger lists all project declarations, whereas the #print axioms commands target selected names, including some definitions.

The check starts in a fresh process with just the imports from the corresponding source plus Lean.Elab.Command and Lean.Replay. It reads the exported module as data. It calibrates acceptance and rejection, excludes unsafe and partial non-theorems, rejects local axioms and proof placeholders, and replays the remaining declarations. It compares parameters, types and bodies after replay. The standalone command body is in replay.txt. The joint one is in joint/replay.txt. The path /orig/WeightedGrowth.olean is the temporary virtual mount in the WebAssembly runtime.

## How to inspect the checks

Run the commands in the [project guide](../README.md). The native runner compares source digests, principal statements, requested axiom reports, project references, selected dependency counts and declaration lists. The [native comparison](native/audit_records.py) reads saved outputs only. The [second checker](secondary/README.md) builds pinned sources and checks the native objects.

For the native run, [Mathlib](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and eight inherited dependencies were checked against their Git revisions. The run used the Mathlib binary cache. The WebAssembly records use a precompiled library whose individual source revisions could not be independently established. The Lake manifest pins native reproduction.

The checks concern formal declarations relative to imported libraries. The native checkers share the object loader, libraries and runtime. Their agreement cannot certify the interpretation of the journal text, the translation into Lean or a claim of priority.
