# Weighted Growth in Nilpotent Groups and the Growth Alternative for Linear Semigroups

Helin Zhao · Beijing Starixs Technology Co., Ltd. · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Manuscript](WeightedGrowth.pdf) · [LaTeX](paper/main.tex) · [Statement map](Statements.md) · [Reproduction notes](verification/README.md)

We give a candidate argument for the growth alternative for finitely generated matrix semigroups over arbitrary fields. Its counting step compares the growth of weighted products in a virtually nilpotent group with that of the distinct letter values. The manuscript has not undergone independent expert review. We make no priority claim.

The numbering follows the [published article by Cedó and Okniński](https://doi.org/10.1016/j.aim.2006.11.004). Conjectures 4.4, 4.5 and 4.6 in the journal correspond to 4.1, 4.2 and 4.3 in the preprint.

## Inspect the statements

[MainResults.lean](checks/MainResults.lean) prints the definitions and queries theorems and their axioms. Read the [captured output](checks/MainResults.txt) without installing Lean.

| Result | Entry point | Scope |
|---|---|---|
| A | `WG.Rate.rateEquality` | Product balls and distinct letter values have the same upper exponential rate. The rank argument uses the zero-rate implication. |
| B | `WG.Public.matrix` | Arbitrary field, positive dimension, finite nonempty family. The free pair and the identity range over the generated semigroup. |
| Journal 4.4 | `WG.Journal.conjecture44` | An explicit subsemigroup with a finite generating family. The growth predicate excludes an eventual exponential lower bound. |
| C | `WG.Uniform.theoremC` | Exact rational matrices. A common word pair depends only on dimension. |
| Time bounds | `WG.EndToEnd.full_time` and `WG.Valid.allStrings` | The polynomial bounds for fixed dimension cover canonical legal inputs. The separate all-string bound is computable. |
| Dimension two | `WG.Eight.optimal` and `WG.Scan.threeScans` | The optimal maximum side length is eight over a field admitting a real embedding. The scan bound counts list visits. |

The [statement map](Statements.md) links the results to their proofs. Section 4 follows the spectral and linear argument of the formal development. The interpretation of the published statements remains a separate mathematical question.

## Reproduce the checks

The sources were compiled with Lean and Mathlib 4.36.0 on native Windows x64 and under WebAssembly. The two builds agree on the 5,098 joint theorems, declaration names and kinds, project references and 3,024 requested axiom reports. A native [Lean4Lean replay](verification/secondary/README.md) checked the same 8,072 declarations in one pass. The historical module runs separately and has overlapping definitions.

These commands inspect saved records using Python 3.11 or later.

~~~console
python3 -B verification/lockcheck.py
python3 -B verification/ledger.py
python3 -B verification/native/audit_records.py
~~~

For a fresh native run, keep the supplied [Lake lock](lake-manifest.json). Replace python3 with python on Windows when appropriate. Start with unused output directories.

~~~console
lake exe cache get
python3 -B verification/lockcheck.py --installed
lake env python3 -B verification/native.py native-results --keep-olean
lake env python3 -B verification/secondary/recheck.py native-results --output secondary-results
~~~

The first command obtains the dependencies and cache artifacts. The last fetches hash-locked checker sources unless a local source directory is supplied. See the [environment and trust boundaries](verification/README.md), [native guide](verification/native/README.md) and [secondary checker](verification/secondary/README.md). The manuscript builds from the self-contained LaTeX source in paper/main.tex.

## Supplementary checks for Section 4

The [local-to-global statement](https://www.sciencedirect.com/science/article/pii/0022404995001045) appears in Okniński and Salwa (1995), Corollary 2, p. 217. Their Theorem 1 and assertion (*) on p. 212 cover the invertible semigroup criterion. We include a proof following the Lean development.

* [LocalEquivalence.lean](audit/LocalEquivalence.lean) states the two directions of Proposition 4.13 for any multiplicatively closed family in the general linear group over a finitely generated field. [Statements and axioms](audit/extra/LocalEquivalence.txt).
* [FieldBoundary.lean](audit/FieldBoundary.lean) checks the counterexample over the algebraic closure of the field of two elements. [Statements and axioms](audit/extra/FieldBoundary.txt).

After the native build above, use a fresh output directory for the combined replay.

~~~console
lake env python3 -B audit/check_extra.py . native-results extra-results
~~~

This command uses the same pinned secondary checker as the main replay. Supply its sources with --source if working offline. The two supplementary files were checked natively. The [four-module replay](audit/extra/summary.json) includes the two main files and gives 8,099 checked declarations, including 5,120 theorem declarations. Only the [additional 27 declarations](audit/extra/extra-declarations.tsv) are new to that count. Some are generated by Lean. The historical module remains separate. For the raw logs see [Lean](audit/extra/CheckNative.txt) and [Lean4Lean](audit/extra/CheckSecond.txt).

## Finite checks

Run python3 checks/law8.py to partition the nonempty binary words of length at most eight by their signatures on the specified matrix pairs. Run python3 checks/short_test.py for the finite comparison between the dimension-two test and a lift. The Lean examples in [ScanExamples.lean](checks/ScanExamples.lean) call WG.Scan.run over the rationals. The [recorded pairs](checks/ScanExamples.txt) give acceptance and list visits. The examples and Python runs are diagnostic only.

## Authorship and use

The manuscript discloses the use of OpenAI Codex in developing arguments, checking examples, writing and formalization. No license for redistribution or adaptation is specified here. The repository does not include third-party article files, Lean binaries or Mathlib artifacts.
