# Weighted Growth in Nilpotent Groups and the Growth Alternative for Linear Semigroups

Helin Zhao · Beijing Starixs Technology Co., Ltd. · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Full preprint, 80 pages](WeightedGrowth.pdf) · [Standalone LaTeX source](paper/main.tex) · [Reading edition, 19 pages](Core.pdf) · [Reading edition source](paper/reading.tex) · [Statement map](Statements.md) · [Reproduction notes](#reproduce-the-checks) · [Algorithms and supplementary checks](Guide.md)

We give a candidate argument for the growth alternative for finitely generated matrix semigroups over arbitrary fields. Its counting step compares the growth of weighted products in a virtually nilpotent group with that of the distinct letter values. The manuscript has not undergone independent expert review. We make no priority claim.

Conjecture numbers follow the [published article by Cedó and Okniński](https://doi.org/10.1016/j.aim.2006.11.004). Conjectures 4.4, 4.5 and 4.6 in the journal correspond to 4.1, 4.2 and 4.3 in the preprint.

[Combined replay](extensions/structured/records/summary.json) · [Dimension criterion](extensions/unbounded/records/Characterization.txt) · [Dependency audit](extensions/structured/records/paths.json)

The main argument passes from the weighted counting estimate in Section 2 through the local group reduction in Section 3 to rank induction in Section 4. Theorem C states the two machine bounds. Section 5.4 explains their constants and Section D.2 accounts for compilation and execution. Section 6 shows why the growth alternative requires finite dimension. The appendices contain supporting proofs, refinements and implementation details.

Theorems A, B and C appear together on page 2. The full preprint includes all nine appendices. Its single LaTeX file includes the bibliography and compiles without the repository or the Lean environment.

## Inspect the statements

[MainResults.lean](checks/MainResults.lean) prints the definitions and queries theorems and their axioms. Read the [captured output](checks/MainResults.txt) without installing Lean.

| Result | Entry point | Scope |
|---|---|---|
| A | `WG.Rate.rateEquality` | Product balls and distinct letter values have the same upper exponential rate. The rank argument uses the zero-rate implication. |
| B | `WG.Public.matrix` | Arbitrary field, positive dimension, finite nonempty family. The free pair and the identity range over the generated semigroup. |
| Journal 4.4 | `WG.Journal.conjecture44` | An explicit subsemigroup with a finite generating family. The growth predicate excludes an eventual exponential lower bound. |
| C | `WG.Uniform.theoremC` | Exact rational matrices. A common word pair depends only on dimension. |
| C, machine bounds | `WG.EndToEnd.full_time` and [`BodyCheck.rational_pipeline`](checks/ManuscriptCheck.lean) | On each canonical rational input, the two timed machines and the finite test agree. |
| Finite dimension, Corollary 6.3 | [Dimension criterion](extensions/unbounded/Characterization.lean) and [two operators](extensions/unbounded/BinaryBound.lean) | On every infinite-dimensional space there exist two operators generating exponential growth. Each positive product has fifth power zero. For each vector all sufficiently long words annihilate it. |

## Checking the paper against Lean

[ManuscriptCheck.lean](checks/ManuscriptCheck.lean) · [Statements and definitions](checks/ManuscriptCheck.txt) · [35 axiom reports](checks/ManuscriptAxioms.txt)

The [combined check](extensions/structured/records/summary.json) covers 314 modules. The native Lean kernel and Lean4Lean accepted the same 13,262 declarations, including 9,132 theorems. They share imported libraries and the object loader. A [dependency check](extensions/structured/records/paths.json) covers the extensions. The historical module has its own records.

The manuscript check queries 31 of those theorems and adds four proofs checked separately by native Lean. These four are outside the replay totals.

| Paper | What the additional proof checks |
|---|---|
| Theorem B | `BodyCheck.matrix_on_S` quantifies both the free pair and all substitutions for an identity over the specified semigroup. |
| Theorem C | `BodyCheck.rational_pipeline` relates both machine outputs to the journal growth predicate, the specified identity and the finite verdict on the same input. It includes the two step bounds and the bound on retained products. |
| Proposition 6.1 | `BodyCheck.local_theoremC_word` uses the exact words of Theorem C for an arbitrary rational matrix semigroup. |
| Theorem 6.2 | `BodyCheck.countable_bases` gives bases indexed by the natural numbers for the two spaces in the construction. |

All 35 reports list only `propext`, `Classical.choice` and `Quot.sound`. The correspondence between the formal predicates and the published questions remains a matter for mathematical review. The two-generator construction proves fifth-power vanishing. The separate observation about cube-free words uses a literature result outside this check.

Theorem C uses a computable factor depending on the dimension. A uniform polynomial bound in total input length for variable dimension remains open in this work. Separate algorithms have different time and space guarantees. See the [algorithm guide](Guide.md) for their hypotheses and the limits of the Python implementations.

## Reproduce the checks

The [pinned environment](lake-manifest.json) uses Lean 4.36.0 and Mathlib. Run the following from the repository root with Python 3.11 or later. On Windows, use `python` if appropriate. The first three commands inspect the archived evidence without rebuilding the proof terms.

~~~console
python3 -B verification/lockcheck.py
python3 -B verification/ledger.py
python3 -B verification/native/audit_records.py
~~~

For a source rebuild, start with unused output directories. The combined check obtains the pinned secondary checker sources unless supplied locally. The last command compiles the additional proofs, compares the transcript, checks the axiom reports and looks up the 31 earlier results in both replay ledgers.

~~~console
lake exe cache get
python3 -B verification/lockcheck.py --installed
lake env python3 -B verification/native.py native-results --keep-olean
lake env python3 -B extensions/structured/verify.py . native-results combined-results
lake env python3 -B checks/check_manuscript.py combined-results
~~~

See the [verification notes](verification/README.md), [native guide](verification/native/README.md), [secondary checker](verification/secondary/README.md) and [further checks](Guide.md). The PDFs are built from the standalone files in [paper](paper/).

## Authorship and use

The manuscript discloses the use of OpenAI Codex in developing arguments, checking examples, writing and formalization. No license for redistribution or adaptation is specified here. The repository does not include third-party article files, Lean binaries or Mathlib artifacts.
