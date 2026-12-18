# Statements and proof locations

Read the [principal definitions and signatures](checks/MainResults.txt) alongside the [78 selected axiom reports](verification/native/main-axioms.txt). Line numbers refer to this source snapshot. The identifier remains the primary key. The main map identifies replayed declarations. Four separate native checks are listed at the end. T marks theorems and D marks definitions or other declarations.

| Paper location | Entry point and scope |
|---|---|
| Theorem A and Section 2 | [Arbitrary rates](lean/WeightedGrowth.lean#L36519), [shared heavy list](lean/WeightedGrowth.lean#L36073), [rate comparison](lean/WeightedGrowth.lean#L36264), [minimum-cost reduction](lean/WeightedGrowth.lean#L36429) and [zero rate](lean/WeightedGrowth.lean#L32576). The formal proofs use profiles. |
| Proposition 3.1 and Proposition B.4 | [Ideal transfer](lean/WeightedGrowth.lean#L32527) and [sequence property](lean/WeightedGrowth.lean#L32607). For the equivalence see [direct coding](lean/WeightedGrowth.lean#L33626) and [shell repair](lean/History.lean#L7608). |
| Theorem B | [Matrix statement](lean/WeightedGrowth.lean#L17416) with [ball, free pair and law](lean/WeightedGrowth.lean#L17232). See also the [journal predicate](lean/WeightedGrowth.lean#L31796) and [theorem for an explicit semigroup](lean/WeightedGrowth.lean#L32049). |
| Proposition 3.2 and Appendix A | [Positive dichotomy](lean/WeightedGrowth.lean#L14040), [spectral construction](lean/WeightedGrowth.lean#L17031) and [local-to-global step](lean/WeightedGrowth.lean#L13982). The exposition follows this route. See the detailed map below. |
| Section 4 | [Transport](lean/WeightedGrowth.lean#L6435), [finite-width bounds](lean/WeightedGrowth.lean#L6721), [rank descent](lean/WeightedGrowth.lean#L6810) and [matrix instantiation](lean/WeightedGrowth.lean#L8079). The explicit binomial width is checked in Further.lean. |
| Theorem C and Section 5 | [Rational law and basis verdict](lean/WeightedGrowth.lean#L19690), [left extensions](lean/WeightedGrowth.lean#L19021), [test counts](lean/WeightedGrowth.lean#L20031) and [agreement with the timed program](lean/WeightedGrowth.lean#L23126). |
| Appendix G | [Commuting squares](lean/WeightedGrowth.lean#L36889), [fixed word](lean/WeightedGrowth.lean#L37069), [finite certificate](lean/WeightedGrowth.lean#L193), [lower bound](lean/WeightedGrowth.lean#L37288), [minimum length](lean/WeightedGrowth.lean#L37341), [two-step test](lean/WeightedGrowth.lean#L37596) and [failure for length one](lean/WeightedGrowth.lean#L37628). The separate scan count is checked in Further.lean. |
| Theorem C, Sections 5.4 and D.2 | [Canonical input bounds](lean/WeightedGrowth.lean#L31345) and [all-input validation](lean/WeightedGrowth.lean#L34489) are distinct guarantees. The explicit bounds for the two tape models refer to canonical inputs. |
| Examples B.1 and B.2 | [WG.Sparse.example23](lean/Further.lean#L314), [WG.LocalTree.example24](lean/Further.lean#L749), [WG.LocalTree.rateWitness](lean/Further.lean#L2023) |
| Lemma 4.1 | [WG.Width.matrix](lean/Further.lean#L1033), [WG.Width.cauchyBinet](lean/Further.lean#L808) |
| Proposition 5.1 | [WG.FGWord.zeroCase](lean/Further.lean#L1481), [WG.FGWord.primeCase](lean/Further.lean#L1491), [WG.FGWord.Conclusion](lean/Further.lean#L1437), [WG.FGWord.proposition61](lean/Further.lean#L1499) |
| Lemma 5.2 | [WG.Many.representatives](lean/Further.lean#L1616) |
| Lemma G.1 | [WG.RankDeletion.sets](lean/Further.lean#L1702), [WG.RankDeletion.deleteLow](lean/Further.lean#L1748), [WG.RankDeletion.deleteGrowth](lean/Further.lean#L1787) |
| After Proposition G.3 | [WG.Scan.run](lean/Further.lean#L1869), [WG.Scan.threeScans](lean/Further.lean#L1999) |

## Invertible semigroups and local groups

The following entries identify the formal steps. Some rows combine several statements or specialize an abstract result. The paper uses ordinary matrix notation. The development uses representations, conjugation on spans and field extensions. The auxiliary formulation in prose can differ from the precise signature of an individual Lean lemma.

| Number | Argument | Lean sources |
|---|---|---|
| A.1 | Roots of unity | [WG.Spectrum.generatedField](lean/WeightedGrowth.lean#L12322), [WG.FGWord.constants](lean/Further.lean#L1065), [WG.FGWord.transfer](lean/Further.lean#L1198), [WG.FGWord.zeroDvd](lean/Further.lean#L1146), [WG.FGWord.finiteKill](lean/Further.lean#L1179) |
| A.2 | Translations and finite image | [WG.Forward.vanish](lean/WeightedGrowth.lean#L14997), [WG.Forward.finiteValues](lean/WeightedGrowth.lean#L15081), [WG.Sample.charIndex](lean/WeightedGrowth.lean#L13165) |
| A.3 | Unipotent action and central kernel | [WG.Uni.centralKernel](lean/WeightedGrowth.lean#L12991) |
| A.4 | Triangular span and conjugation | [WG.Hull.upperBasis](lean/WeightedGrowth.lean#L12792), [WG.Step.liftLoc](lean/WeightedGrowth.lean#L13644), [WG.Step.spanAdj](lean/WeightedGrowth.lean#L13738), [WG.Step.external](lean/WeightedGrowth.lean#L13758) |
| A.5 | Positive generators after restriction | [WG.Forward.common](lean/WeightedGrowth.lean#L14358), [WG.Forward.fraction](lean/WeightedGrowth.lean#L14400), [WG.Forward.descend](lean/WeightedGrowth.lean#L14420) |
| A.6 | Affine images | [WG.Forward.affine](lean/WeightedGrowth.lean#L14565) |
| A.7 | Triangular representations | [WG.Forward.upper](lean/WeightedGrowth.lean#L14914), [WG.Forward.upperBasis](lean/WeightedGrowth.lean#L14922) |
| A.8 | Absolute value separating a nontorsion element | [WG.Value.detectComplete](lean/WeightedGrowth.lean#L16851) |
| A.9 | Rank-one limit and finite orbit | [WG.Forward.rankOneOrbitBound](lean/WeightedGrowth.lean#L15846) |
| A.10 | Irreducible constituents | [WG.Forward.eigenOrRatio](lean/WeightedGrowth.lean#L16115), [WG.Forward.spectral](lean/WeightedGrowth.lean#L17031), [WG.Forward.exclude](lean/WeightedGrowth.lean#L16143) |
| A.11 | Finite invertible case | [WG.Forward.triangular](lean/WeightedGrowth.lean#L15465), [WG.Forward.linear](lean/WeightedGrowth.lean#L16166), [WG.Forward.finiteCase](lean/WeightedGrowth.lean#L17063) |
| A.12 | Passage from finitely generated subgroups | [WG.Hull.stabilize](lean/WeightedGrowth.lean#L11996), [WG.Passage.powerControl](lean/WeightedGrowth.lean#L13867), [WG.Passage.onHull](lean/WeightedGrowth.lean#L13923), [WG.Passage.locallyVirtual](lean/WeightedGrowth.lean#L13982) |
| 3.2 | Positive semigroups of arbitrary size | [WG.Passage.localFinite](lean/WeightedGrowth.lean#L12128), [WG.Passage.localToGlobal](lean/WeightedGrowth.lean#L13997), [WG.Passage.invertibleOfFinite](lean/WeightedGrowth.lean#L14001), [WG.Forward.finiteCase](lean/WeightedGrowth.lean#L17063), [WG.Rate.rateEquality](lean/WeightedGrowth.lean#L36519) |
| A.13 | Interpolation with multiplicities | [WG.Power.twoRoots](lean/WeightedGrowth.lean#L17695), [WG.Power.improve](lean/WeightedGrowth.lean#L17800), [WG.Power.inSpan](lean/WeightedGrowth.lean#L17890), [WG.FGWord.frobeniusSpan](lean/Further.lean#L1244) |
| A.14 | Commutators and simultaneous swaps | [WG.Power.stricter](lean/WeightedGrowth.lean#L17947), [WG.Power.commuteStep](lean/WeightedGrowth.lean#L18004), [WG.Power.spanSwaps](lean/WeightedGrowth.lean#L18025), [WG.Power.coordinateSwaps](lean/WeightedGrowth.lean#L18075), [WG.FGWord.groupSwaps](lean/Further.lean#L1314) |

## Numbering in archived source comments

The table resolves older manuscript references in the checked sources and the example code. The original identifiers and source files are preserved for reproducibility. References to the journal article keep its own numbering.

| Source | Number in the source | Current manuscript |
|---|---|---|
| FieldBoundary.lean and LocalCriterion.lean | 4.12 | Lemma A.12 |
| LocalEquivalence.lean and LocalCriterion.lean | 4.13 | Proposition 3.2 |
| Further.lean | 6.1 | Proposition 5.1 |
| Further.lean | 7.1 | Lemma G.1 |
| test_central_growth.py | 6.26 | Proposition E.5 |

## Identifier index

| Name | Kind | Source |
|---|---|---|
| WG.Batch.build_iff | T | [WeightedGrowth.lean line 21421](lean/WeightedGrowth.lean#L21421) |
| WG.Count.weightedGrowth | T | [WeightedGrowth.lean line 4770](lean/WeightedGrowth.lean#L4770) |
| WG.Derived.theorem52 | T | [WeightedGrowth.lean line 33626](lean/WeightedGrowth.lean#L33626) |
| WG.Effective.compile | T | [WeightedGrowth.lean line 31259](lean/WeightedGrowth.lean#L31259) |
| WG.Eight.commute | T | [WeightedGrowth.lean line 37023](lean/WeightedGrowth.lean#L37023) |
| WG.Eight.eight | T | [WeightedGrowth.lean line 37069](lean/WeightedGrowth.lean#L37069) |
| WG.Eight.identity_of_commute | T | [WeightedGrowth.lean line 36942](lean/WeightedGrowth.lean#L36942) |
| WG.Eight.liftTwo | T | [WeightedGrowth.lean line 36967](lean/WeightedGrowth.lean#L36967) |
| WG.Eight.noPairOfLift | T | [WeightedGrowth.lean line 36989](lean/WeightedGrowth.lean#L36989) |
| WG.Eight.optimal | T | [WeightedGrowth.lean line 37341](lean/WeightedGrowth.lean#L37341) |
| WG.Eight.sandwich | T | [WeightedGrowth.lean line 36930](lean/WeightedGrowth.lean#L36930) |
| WG.Eight.shortest | T | [WeightedGrowth.lean line 37322](lean/WeightedGrowth.lean#L37322) |
| WG.Eight.universal | T | [WeightedGrowth.lean line 37316](lean/WeightedGrowth.lean#L37316) |
| WG.Eight.virtualOfCountable | T | [WeightedGrowth.lean line 37012](lean/WeightedGrowth.lean#L37012) |
| WG.Eight.words | T | [WeightedGrowth.lean line 36927](lean/WeightedGrowth.lean#L36927) |
| WG.EndToEnd.build | T | [WeightedGrowth.lean line 31090](lean/WeightedGrowth.lean#L31090) |
| WG.EndToEnd.coefficient | T | [WeightedGrowth.lean line 31093](lean/WeightedGrowth.lean#L31093) |
| WG.EndToEnd.full_time | T | [WeightedGrowth.lean line 31363](lean/WeightedGrowth.lean#L31363) |
| WG.Forward.eigenOrRatio | T | [WeightedGrowth.lean line 16115](lean/WeightedGrowth.lean#L16115) |
| WG.Forward.finiteCase | T | [WeightedGrowth.lean line 17063](lean/WeightedGrowth.lean#L17063) |
| WG.Forward.linear | T | [WeightedGrowth.lean line 16166](lean/WeightedGrowth.lean#L16166) |
| WG.Forward.positiveAlternative | T | [WeightedGrowth.lean line 17060](lean/WeightedGrowth.lean#L17060) |
| WG.Forward.rankOneOrbit | T | [WeightedGrowth.lean line 15870](lean/WeightedGrowth.lean#L15870) |
| WG.Forward.spectral | T | [WeightedGrowth.lean line 17031](lean/WeightedGrowth.lean#L17031) |
| WG.Forward.theoremB | T | [WeightedGrowth.lean line 17066](lean/WeightedGrowth.lean#L17066) |
| WG.Generated.theorem52_generated | T | [History.lean line 7760](lean/History.lean#L7760) |
| WG.Gr.separate | T | [WeightedGrowth.lean line 2498](lean/WeightedGrowth.lean#L2498) |
| WG.Journal.FreeInside | D | [WeightedGrowth.lean line 32043](lean/WeightedGrowth.lean#L32043) |
| WG.Journal.LinearClaim | D | [WeightedGrowth.lean line 32049](lean/WeightedGrowth.lean#L32049) |
| WG.Journal.Roots | D | [WeightedGrowth.lean line 31798](lean/WeightedGrowth.lean#L31798) |
| WG.Journal.Subexp | D | [WeightedGrowth.lean line 32031](lean/WeightedGrowth.lean#L32031) |
| WG.Journal.Weak | D | [WeightedGrowth.lean line 31796](lean/WeightedGrowth.lean#L31796) |
| WG.Journal.conjecture44 | T | [WeightedGrowth.lean line 32055](lean/WeightedGrowth.lean#L32055) |
| WG.Journal.free_embedding | T | [WeightedGrowth.lean line 32069](lean/WeightedGrowth.lean#L32069) |
| WG.Journal.real_ball_iff | T | [WeightedGrowth.lean line 32034](lean/WeightedGrowth.lean#L32034) |
| WG.Journal.weak_roots_semigroup | T | [WeightedGrowth.lean line 31846](lean/WeightedGrowth.lean#L31846) |
| WG.Large.conjecture45 | T | [WeightedGrowth.lean line 32537](lean/WeightedGrowth.lean#L32537) |
| WG.Large.conjecture46 | T | [WeightedGrowth.lean line 32613](lean/WeightedGrowth.lean#L32613) |
| WG.Large.theoremA | T | [WeightedGrowth.lean line 32576](lean/WeightedGrowth.lean#L32576) |
| WG.MachineC.agrees | T | [WeightedGrowth.lean line 23126](lean/WeightedGrowth.lean#L23126) |
| WG.Page687.theorem52 | T | [History.lean line 7608](lean/History.lean#L7608) |
| WG.Passage.FiniteCase | D | [WeightedGrowth.lean line 12117](lean/WeightedGrowth.lean#L12117) |
| WG.Passage.PositiveAlternative | D | [WeightedGrowth.lean line 14040](lean/WeightedGrowth.lean#L14040) |
| WG.Passage.locallyVirtual | T | [WeightedGrowth.lean line 13982](lean/WeightedGrowth.lean#L13982) |
| WG.Power.compactM | D | [WeightedGrowth.lean line 18341](lean/WeightedGrowth.lean#L18341) |
| WG.Power.spanSwaps | T | [WeightedGrowth.lean line 18025](lean/WeightedGrowth.lean#L18025) |
| WG.Public.Free | D | [WeightedGrowth.lean line 17235](lean/WeightedGrowth.lean#L17235) |
| WG.Public.Law | D | [WeightedGrowth.lean line 17239](lean/WeightedGrowth.lean#L17239) |
| WG.Public.ball | D | [WeightedGrowth.lean line 17232](lean/WeightedGrowth.lean#L17232) |
| WG.Public.ballFinite | T | [WeightedGrowth.lean line 17396](lean/WeightedGrowth.lean#L17396) |
| WG.Public.matrix | T | [WeightedGrowth.lean line 17416](lean/WeightedGrowth.lean#L17416) |
| WG.Rail.arcTests | T | [WeightedGrowth.lean line 8079](lean/WeightedGrowth.lean#L8079) |
| WG.Rail.frames | T | [WeightedGrowth.lean line 6435](lean/WeightedGrowth.lean#L6435) |
| WG.Rail.matrixIdentity | T | [WeightedGrowth.lean line 8840](lean/WeightedGrowth.lean#L8840) |
| WG.Rail.tagBases | T | [WeightedGrowth.lean line 6748](lean/WeightedGrowth.lean#L6748) |
| WG.Rail.tagBound | T | [WeightedGrowth.lean line 6725](lean/WeightedGrowth.lean#L6725) |
| WG.Rate.arbitraryRateBound | T | [WeightedGrowth.lean line 36476](lean/WeightedGrowth.lean#L36476) |
| WG.Rate.bareValid | T | [WeightedGrowth.lean line 35926](lean/WeightedGrowth.lean#L35926) |
| WG.Rate.basic | T | [WeightedGrowth.lean line 36366](lean/WeightedGrowth.lean#L36366) |
| WG.Rate.chooseSlack | T | [WeightedGrowth.lean line 36208](lean/WeightedGrowth.lean#L36208) |
| WG.Rate.compare | T | [WeightedGrowth.lean line 36264](lean/WeightedGrowth.lean#L36264) |
| WG.Rate.countableLetters | T | [WeightedGrowth.lean line 36416](lean/WeightedGrowth.lean#L36416) |
| WG.Rate.expensive | T | [WeightedGrowth.lean line 35825](lean/WeightedGrowth.lean#L35825) |
| WG.Rate.finiteProducts | T | [WeightedGrowth.lean line 36324](lean/WeightedGrowth.lean#L36324) |
| WG.Rate.fracBetween | T | [WeightedGrowth.lean line 36147](lean/WeightedGrowth.lean#L36147) |
| WG.Rate.globalBound | T | [WeightedGrowth.lean line 36178](lean/WeightedGrowth.lean#L36178) |
| WG.Rate.intervalRuns | T | [WeightedGrowth.lean line 35975](lean/WeightedGrowth.lean#L35975) |
| WG.Rate.joint | T | [WeightedGrowth.lean line 36073](lean/WeightedGrowth.lean#L36073) |
| WG.Rate.mono | T | [WeightedGrowth.lean line 36137](lean/WeightedGrowth.lean#L36137) |
| WG.Rate.omegaRate | D | [WeightedGrowth.lean line 36134](lean/WeightedGrowth.lean#L36134) |
| WG.Rate.rateEquality | T | [WeightedGrowth.lean line 36519](lean/WeightedGrowth.lean#L36519) |
| WG.Rate.recover | T | [WeightedGrowth.lean line 36036](lean/WeightedGrowth.lean#L36036) |
| WG.Rate.reduceLabels | T | [WeightedGrowth.lean line 36429](lean/WeightedGrowth.lean#L36429) |
| WG.Rate.singletons | T | [WeightedGrowth.lean line 36422](lean/WeightedGrowth.lean#L36422) |
| WG.Rate.strictEventually | T | [WeightedGrowth.lean line 36235](lean/WeightedGrowth.lean#L36235) |
| WG.Short.certificate | T | [WeightedGrowth.lean line 193](lean/WeightedGrowth.lean#L193) |
| WG.Short.lower | T | [WeightedGrowth.lean line 37288](lean/WeightedGrowth.lean#L37288) |
| WG.Short.pair_slow | T | [WeightedGrowth.lean line 37226](lean/WeightedGrowth.lean#L37226) |
| WG.Short.separate | T | [WeightedGrowth.lean line 37111](lean/WeightedGrowth.lean#L37111) |
| WG.Spectrum.Bounds | D | [WeightedGrowth.lean line 12173](lean/WeightedGrowth.lean#L12173) |
| WG.Squares.ab_normal | T | [WeightedGrowth.lean line 36802](lean/WeightedGrowth.lean#L36802) |
| WG.Squares.centralizer | T | [WeightedGrowth.lean line 36664](lean/WeightedGrowth.lean#L36664) |
| WG.Squares.comm_index | T | [WeightedGrowth.lean line 36729](lean/WeightedGrowth.lean#L36729) |
| WG.Squares.commuteSquares | T | [WeightedGrowth.lean line 36889](lean/WeightedGrowth.lean#L36889) |
| WG.Squares.finiteProjective | T | [WeightedGrowth.lean line 36612](lean/WeightedGrowth.lean#L36612) |
| WG.Squares.invariant_line | T | [WeightedGrowth.lean line 36820](lean/WeightedGrowth.lean#L36820) |
| WG.Squares.nil_ab | T | [WeightedGrowth.lean line 36773](lean/WeightedGrowth.lean#L36773) |
| WG.Squares.on_line | T | [WeightedGrowth.lean line 36861](lean/WeightedGrowth.lean#L36861) |
| WG.TwoStep.criterion | T | [WeightedGrowth.lean line 37596](lean/WeightedGrowth.lean#L37596) |
| WG.TwoStep.oneFails | T | [WeightedGrowth.lean line 37628](lean/WeightedGrowth.lean#L37628) |
| WG.TwoStep.sign_slow | T | [WeightedGrowth.lean line 37568](lean/WeightedGrowth.lean#L37568) |
| WG.TwoStep.slow_test | T | [WeightedGrowth.lean line 37583](lean/WeightedGrowth.lean#L37583) |
| WG.TwoStep.test_sign | T | [WeightedGrowth.lean line 37497](lean/WeightedGrowth.lean#L37497) |
| WG.Uniform.basisBound | T | [WeightedGrowth.lean line 19683](lean/WeightedGrowth.lean#L19683) |
| WG.Uniform.counts | T | [WeightedGrowth.lean line 20031](lean/WeightedGrowth.lean#L20031) |
| WG.Uniform.pair | D | [WeightedGrowth.lean line 19544](lean/WeightedGrowth.lean#L19544) |
| WG.Uniform.pairInfo | T | [WeightedGrowth.lean line 19586](lean/WeightedGrowth.lean#L19586) |
| WG.Uniform.theoremC | T | [WeightedGrowth.lean line 19698](lean/WeightedGrowth.lean#L19698) |
| WG.Valid.allStrings | T | [WeightedGrowth.lean line 34502](lean/WeightedGrowth.lean#L34502) |

| WG.Sparse.rich | T | [Further.lean line 155](lean/Further.lean#L155) |
| WG.Sparse.weak_input | T | [Further.lean line 226](lean/Further.lean#L226) |
| WG.Sparse.example23 | T | [Further.lean line 314](lean/Further.lean#L314) |
| WG.LocalTree.locally_two | T | [Further.lean line 461](lean/Further.lean#L461) |
| WG.LocalTree.read_bits | T | [Further.lean line 599](lean/Further.lean#L599) |
| WG.LocalTree.exponential | T | [Further.lean line 665](lean/Further.lean#L665) |
| WG.LocalTree.log_rate | T | [Further.lean line 705](lean/Further.lean#L705) |
| WG.LocalTree.example24 | T | [Further.lean line 749](lean/Further.lean#L749) |
| WG.Width.cauchyBinet | T | [Further.lean line 808](lean/Further.lean#L808) |
| WG.Width.width | T | [Further.lean line 824](lean/Further.lean#L824) |
| WG.Width.path | T | [Further.lean line 875](lean/Further.lean#L875) |
| WG.Width.components | T | [Further.lean line 952](lean/Further.lean#L952) |
| WG.Width.lemma51 | T | [Further.lean line 966](lean/Further.lean#L966) |
| WG.Width.representation | T | [Further.lean line 1019](lean/Further.lean#L1019) |
| WG.Width.matrix | T | [Further.lean line 1033](lean/Further.lean#L1033) |
| WG.FGWord.constants | T | [Further.lean line 1065](lean/Further.lean#L1065) |
| WG.FGWord.transfer | T | [Further.lean line 1198](lean/Further.lean#L1198) |
| WG.FGWord.frobeniusSpan | T | [Further.lean line 1244](lean/Further.lean#L1244) |
| WG.FGWord.groupSwaps | T | [Further.lean line 1314](lean/Further.lean#L1314) |
| WG.FGWord.result | T | [Further.lean line 1443](lean/Further.lean#L1443) |
| WG.FGWord.zeroCase | T | [Further.lean line 1481](lean/Further.lean#L1481) |
| WG.FGWord.primeCase | T | [Further.lean line 1491](lean/Further.lean#L1491) |
| WG.FGWord.proposition61 | T | [Further.lean line 1499](lean/Further.lean#L1499) |
| WG.Many.coordinate | T | [Further.lean line 1536](lean/Further.lean#L1536) |
| WG.Many.vary | T | [Further.lean line 1552](lean/Further.lean#L1552) |
| WG.Many.familyTest | T | [Further.lean line 1576](lean/Further.lean#L1576) |
| WG.Many.representatives | T | [Further.lean line 1616](lean/Further.lean#L1616) |
| WG.RankDeletion.factor | T | [Further.lean line 1663](lean/Further.lean#L1663) |
| WG.RankDeletion.corner | T | [Further.lean line 1676](lean/Further.lean#L1676) |
| WG.RankDeletion.sets | T | [Further.lean line 1702](lean/Further.lean#L1702) |
| WG.RankDeletion.erase_free | T | [Further.lean line 1718](lean/Further.lean#L1718) |
| WG.RankDeletion.none_left | T | [Further.lean line 1732](lean/Further.lean#L1732) |
| WG.RankDeletion.deleteLow | T | [Further.lean line 1748](lean/Further.lean#L1748) |
| WG.RankDeletion.no_letters | T | [Further.lean line 1763](lean/Further.lean#L1763) |
| WG.RankDeletion.alternative | T | [Further.lean line 1775](lean/Further.lean#L1775) |
| WG.RankDeletion.erase_growth | T | [Further.lean line 1781](lean/Further.lean#L1781) |
| WG.RankDeletion.deleteGrowth | T | [Further.lean line 1787](lean/Further.lean#L1787) |
| WG.Scan.cost | T | [Further.lean line 1874](lean/Further.lean#L1874) |
| WG.Scan.gives | T | [Further.lean line 1894](lean/Further.lean#L1894) |
| WG.Scan.propose_good | T | [Further.lean line 1958](lean/Further.lean#L1958) |
| WG.Scan.threeScans | T | [Further.lean line 1999](lean/Further.lean#L1999) |
| WG.LocalTree.rateWitness | T | [Further.lean line 2023](lean/Further.lean#L2023) |
| WG.LocalTree.cost_formula | T | [Further.lean line 544](lean/Further.lean#L544) |
| WG.FGWord.Conclusion | D | [Further.lean line 1437](lean/Further.lean#L1437) |
| WG.FGWord.words | D | [Further.lean line 1425](lean/Further.lean#L1425) |
| WG.FGWord.degree | D | [Further.lean line 1476](lean/Further.lean#L1476) |
| WG.FGWord.zeroM | D | [Further.lean line 1142](lean/Further.lean#L1142) |
| WG.FGWord.residueM | D | [Further.lean line 1177](lean/Further.lean#L1177) |
| WG.FGWord.HasFree | D | [Further.lean line 1430](lean/Further.lean#L1430) |
| WG.FGWord.Satisfies | D | [Further.lean line 1434](lean/Further.lean#L1434) |
| WG.Width.cyclic | D | [Further.lean line 906](lean/Further.lean#L906) |
| WG.Width.crossings | D | [Further.lean line 865](lean/Further.lean#L865) |
| WG.Scan.run | D | [Further.lean line 1869](lean/Further.lean#L1869) |
| WG.Scan.Good | D | [Further.lean line 1830](lean/Further.lean#L1830) |
| WG.Spectrum.generatedField | T | [WeightedGrowth.lean line 12322](lean/WeightedGrowth.lean#L12322) |
| WG.FGWord.zeroDvd | T | [Further.lean line 1146](lean/Further.lean#L1146) |
| WG.FGWord.finiteKill | T | [Further.lean line 1179](lean/Further.lean#L1179) |
| WG.Forward.vanish | T | [WeightedGrowth.lean line 14997](lean/WeightedGrowth.lean#L14997) |
| WG.Forward.finiteValues | T | [WeightedGrowth.lean line 15081](lean/WeightedGrowth.lean#L15081) |
| WG.Sample.charIndex | T | [WeightedGrowth.lean line 13165](lean/WeightedGrowth.lean#L13165) |
| WG.Uni.centralKernel | T | [WeightedGrowth.lean line 12991](lean/WeightedGrowth.lean#L12991) |
| WG.Hull.upperBasis | T | [WeightedGrowth.lean line 12792](lean/WeightedGrowth.lean#L12792) |
| WG.Step.liftLoc | T | [WeightedGrowth.lean line 13644](lean/WeightedGrowth.lean#L13644) |
| WG.Step.spanAdj | T | [WeightedGrowth.lean line 13738](lean/WeightedGrowth.lean#L13738) |
| WG.Step.external | T | [WeightedGrowth.lean line 13758](lean/WeightedGrowth.lean#L13758) |
| WG.Forward.common | T | [WeightedGrowth.lean line 14358](lean/WeightedGrowth.lean#L14358) |
| WG.Forward.fraction | T | [WeightedGrowth.lean line 14400](lean/WeightedGrowth.lean#L14400) |
| WG.Forward.descend | T | [WeightedGrowth.lean line 14420](lean/WeightedGrowth.lean#L14420) |
| WG.Forward.affine | T | [WeightedGrowth.lean line 14565](lean/WeightedGrowth.lean#L14565) |
| WG.Forward.upper | T | [WeightedGrowth.lean line 14914](lean/WeightedGrowth.lean#L14914) |
| WG.Forward.upperBasis | T | [WeightedGrowth.lean line 14922](lean/WeightedGrowth.lean#L14922) |
| WG.Value.detectComplete | T | [WeightedGrowth.lean line 16851](lean/WeightedGrowth.lean#L16851) |
| WG.Forward.rankOneOrbitBound | T | [WeightedGrowth.lean line 15846](lean/WeightedGrowth.lean#L15846) |
| WG.Forward.exclude | T | [WeightedGrowth.lean line 16143](lean/WeightedGrowth.lean#L16143) |
| WG.Forward.triangular | T | [WeightedGrowth.lean line 15465](lean/WeightedGrowth.lean#L15465) |
| WG.Hull.stabilize | T | [WeightedGrowth.lean line 11996](lean/WeightedGrowth.lean#L11996) |
| WG.Passage.powerControl | T | [WeightedGrowth.lean line 13867](lean/WeightedGrowth.lean#L13867) |
| WG.Passage.onHull | T | [WeightedGrowth.lean line 13923](lean/WeightedGrowth.lean#L13923) |
| WG.Passage.localFinite | T | [WeightedGrowth.lean line 12128](lean/WeightedGrowth.lean#L12128) |
| WG.Passage.localToGlobal | T | [WeightedGrowth.lean line 13997](lean/WeightedGrowth.lean#L13997) |
| WG.Passage.invertibleOfFinite | T | [WeightedGrowth.lean line 14001](lean/WeightedGrowth.lean#L14001) |
| WG.Power.twoRoots | T | [WeightedGrowth.lean line 17695](lean/WeightedGrowth.lean#L17695) |
| WG.Power.improve | T | [WeightedGrowth.lean line 17800](lean/WeightedGrowth.lean#L17800) |
| WG.Power.inSpan | T | [WeightedGrowth.lean line 17890](lean/WeightedGrowth.lean#L17890) |
| WG.Power.stricter | T | [WeightedGrowth.lean line 17947](lean/WeightedGrowth.lean#L17947) |
| WG.Power.commuteStep | T | [WeightedGrowth.lean line 18004](lean/WeightedGrowth.lean#L18004) |
| WG.Power.coordinateSwaps | T | [WeightedGrowth.lean line 18075](lean/WeightedGrowth.lean#L18075) |

## Local equivalence and the field hypothesis

[LocalEquivalence.matrix413](audit/LocalEquivalence.lean) quantifies over a subsemigroup of GL in universe zero with no generation condition on the subsemigroup. The field hypothesis is WG.Passage.GeneratedField. The forward implication uses the finite result and WG.Passage.localToGlobal. The converse uses a positive law. See the [printed types](audit/extra/LocalEquivalence.txt).

[FieldBoundary.test](audit/FieldBoundary.lean) shows that every finitely generated subgroup of GL over the algebraic closure of the field of two elements in dimension two is virtually nilpotent, while the whole group is not. FieldBoundary.finiteWords gives finiteness, FieldBoundary.noPair rules out a free pair, and FieldBoundary.field_not_fg verifies the failed field hypothesis. See the [printed types](audit/extra/FieldBoundary.txt).

## Extensions on fields and real matrices

The identifiers below are in the Constants namespace. The modules use ordinary Lean Type for fields and groups. The common identity result allows variable sets in any universe. The equality-query states can be in any universe. The original theorem WG.Public.matrix continues to quantify over universes.

| Location | Definitions and proofs |
|---|---|
| Proposition A.15 | [Local and Positive](extensions/LocalCriterion.lean) use lists of group elements and arbitrary subsemigroups respectively. The first local step is finite_any. The equivalence is fixed_dimension. The positive characteristic equivalence for each d at least two is [exact_dimension](extensions/RealBoundary.lean). |
| Field arithmetic | [finite_constants_iff and torsion_iff](extensions/ConstantBounds.lean) compare algebraic constants, roots of unity and bounded-degree exponents. [infinite_constants](extensions/InfiniteConstants.lean) gives a locally finite witness. [both_fail and characteristic_zero](extensions/FieldCriterion.lean) give the obstruction and a characteristic-zero sufficient condition. |
| Remark A.16 | [torsion_obstruction](extensions/TorsionObstruction.lean) uses a multiplier homomorphism with locally finite image. [descend_failure](extensions/RestrictScalars.lean) and [extension_roots](extensions/FieldCriterion.lean) handle one finite extension at a time. |
| Theorem G.5 | [subreal_two](extensions/RealTwo.lean) proves the local result via commuting squares. [affineRealGL](extensions/AffineReal.lean) is faithful. [finite_separation](extensions/AffineSeparation.lean) excludes finitely many slopes. [FreeOn and Common](extensions/FiniteBalls.lean) record the two quantifier orders. [real_prefix and real_threshold](extensions/RealBoundary.lean) give separation and the impossibility of a common law in arbitrary variables. [real_dimension](extensions/Threshold.lean) combines the three equivalent assertions for real matrices in positive dimension. |
| First collision | [prime_window and endpoint_collision](extensions/PrimeWindow.lean) and [real_prime_window](extensions/PrimeExample.lean) distinguish all words below the specified prime and provide a collision at that length. |
| Corollary G.6 | [real_free](extensions/FreeReal.lean) supplies the input pair. In [EqualityQueries](extensions/EqualityQueries.lean), Step has a fixed initial state, Returns encodes finite runs, and trace extracts a finite set of words from any terminating branch. The result no_fast_certificate is one-sided. The consequence no_equality_decider rules out a total correct classifier in this model. |

For a direct review of the combined run see the [new declarations](extensions/records/new-declarations.tsv) and [axiom reports](extensions/records/axioms.txt). Differences in proof route are intentional. For example, the real two-dimensional argument uses a finite-valued characteristic polynomial in Lean and simultaneous diagonalization in the text. Historical comparisons and the supplementary literature discussion are outside the formal claims.

## Identity length in Theorem C.1 and Corollary C.2

The names below belong to LawBound unless qualified. The lower bound assumes a common identity, including every substitution into the generated semigroup. It makes no existence assertion over an arbitrary characteristic-zero field. The formal conclusion implies equal side lengths even for lists that were allowed to be empty initially.

| Step | Formal entry points |
|---|---|
| Test class, any alphabet, restriction to rational tests | [Constants.Common](extensions/FiniteBalls.lean), [distinct_binary](extensions/length/AllOrders.lean), [subexp_embedding and common_rat](extensions/multiplicity/TransferLaw.lean) |
| Word encoding and reversal | [runs_injective and counts_equal](extensions/length/RunPolynomial.lean), [initial_equal](extensions/length/ShiftLaw.lean), [common_reverse and runs_reverse](extensions/length/RunPolynomialTail.lean) |
| Ordered split of each primitive order | [orders](extensions/length/AllOrders.lean), [depth_spec and budget_iff](extensions/multiplicity/Budget.lean) |
| Rational Jordan block tests | [tower](extensions/multiplicity/TowerMoves.lean), [tower_law](extensions/multiplicity/TowerSlow.lean), [Tower.read and tower_dvd](extensions/multiplicity/TowerRead.lean) |
| Count multiplicities and combine | [length_by_order](extensions/multiplicity/OrderSum.lean), [order_dvd, weighted_test and tower_length](extensions/multiplicity/TowerBound.lean) |
| Theorem C.1 | [charZero_length, gain, tower2 through tower6 and tower10](extensions/multiplicity/CharZeroLength.lean), [certificates](extensions/multiplicity/OrderCertificates.lean), [statements](extensions/multiplicity/records/CharZeroLength.txt) |
| Further comparisons | [depth_compare and budget_two_sides](extensions/multiplicity/DepthCompare.lean), [depth_cap and extra_half](extensions/multiplicity/DepthSize.lean), [cubic_gain](extensions/multiplicity/CubicGain.lean) |
| Positive coprime pairs and their weights | [boxPairs and repCount](extensions/multiplicity/BoxPairs.lean), [totient_quadratic](extensions/multiplicity/CubicGain.lean), [heavy_pairs](extensions/multiplicity/HeavyPairs.lean) |
| Product collisions and the moment inequality | [collision](extensions/multiplicity/Collision.lean), [dyadic_sum](extensions/multiplicity/DyadicSum.lean), [pair_moment](extensions/multiplicity/PairMoment.lean) |
| Corollary C.2 | [distinct_quartic, quartic_gain, near_quartic and quartic_dimension](extensions/multiplicity/NearQuartic.lean), [statements](extensions/multiplicity/records/NearQuartic.txt) |

The two-sided budget comparison is an arithmetic inequality about possible block lengths. It does not assert that all tests are of this type. The finite certificates require witnesses for selected orders only. Neither the general formula nor the estimate in terms of the dimension uses a table of numerical examples.

## Uniform results and infinite dimension

| Result | Proof locations | Quantifiers and limits |
|---|---|---|
| Proposition 2.3 | [Finite part](extensions/unbounded/FCSubgroup.lean), [collect](extensions/unbounded/Cheap.lean), [upper and equality](extensions/unbounded/FCRate.lean), [large_of_generated](extensions/unbounded/FCLarge.lean) | Finiteness of conjugacy classes is required only inside the subgroup generated by the letters. Independent universes are allowed for group and alphabet. |
| Proposition B.3 | [Group](extensions/unbounded/LampGroup.lean), [local finiteness](extensions/unbounded/LampFinite.lean), [complete levels](extensions/unbounded/LampCount.lean), [products_all and boundary](extensions/unbounded/LampRate.lean) | Exponent four, one new label per positive integer cost, lower bound at every positive budget. |
| Theorem C.3 | [ShortPower](extensions/unbounded/ShortPower.lean), [ExpUpper](extensions/unbounded/ExpUpper.lean), [test](extensions/unbounded/ShortC.lean), [shortest](extensions/unbounded/AllDimensions.lean) | The exponent covers all orders of totient at most $d(d-1)$. This divisibility requirement can exceed the one needed for actual matrix ratios. The length bound is separate from machine time. |
| Proposition C.4 | [Labelled paths](extensions/unbounded/PathTest.lean), [unbounded](extensions/unbounded/LocalGrowth.lean) | An arbitrary alphabet and a field that may vary with dimension. |
| Proposition 6.1 | [local_matrix, local_rational](extensions/unbounded/LocalGrowth.lean) | An arbitrary subsemigroup. Growth is asserted on its finitely generated parts. For the pair based on Q(d) see local_rational. For the precise pair of Theorem C see the [separate check](#additional-native-checks). |
| Theorem 6.2 | [Square-free count](extensions/unbounded/SquareFree.lean), [suffix action](extensions/unbounded/LocalAction.lean), [four operators](extensions/unbounded/InfiniteBound.lean), [binary encoding](extensions/unbounded/BinaryCore.lean), [binary result](extensions/unbounded/BinaryBound.lean) | For every vector there is a length threshold common to all words acting on that vector. There is no one threshold for all vectors. |
| Corollary 6.3 | [Finite case](extensions/unbounded/FiniteSpace.lean), [arbitrary infinite dimension](extensions/unbounded/EverySpace.lean), [characterization](extensions/unbounded/Characterization.lean) | The field and space have type Type. The endomorphisms are algebraic linear maps. No topology, norm or effectiveness assumption is made. |

The common-law predicate is defined in [FiniteBalls.lean](extensions/FiniteBalls.lean). The [dependency audit](extensions/unbounded/dependencies.py) checks paths for the principal results, including the original A, B and C. The historical derivation and finite diagnostics remain separately identifiable.

## Single power stage and arithmetic cost

| Result | Files and theorem | Scope |
|---|---|---|
| Theorem C.5 | [RatioLower](extensions/period/RatioLower.lean), [SharpPower](extensions/period/SharpPower.lean), [size bounds](extensions/period/LiftBudget.lean) | The exact divisibility criterion has $d\ge2$. The sufficiency statement also covers dimension one. Orders two and higher are realized separately. |
| Lemma C.6 | [PrimeOrbit](extensions/period/PrimeOrbit.lean), [binary case](extensions/period/SharpPower.lean), [intersecting orbits](extensions/period/LeastOrder.lean) | The formal proof uses the needed orbit estimates, with powers of characteristic roots in the odd prime case. |
| Proposition C.7 | [least_order_degree](extensions/period/LeastOrder.lean), [reduced_degree](extensions/period/ReducedOrder.lean) | Divisibility-minimal orders for any rational polynomial, then all orders for irreducible polynomials with reduced support. Neither result is used to establish C. |
| Theorem C.8 | [stabilization](extensions/period/QuadStable.lean), [group argument](extensions/period/Once.lean), [theoremC and shortest](extensions/period/FastC.lean) | One power stage, positive words fixed before the generators. The smallest length is bounded on both sides. |
| Proposition D.1 | [degrees](extensions/period/BiDegree.lean), [lower degree](extensions/period/HomTransfer.lean), [interpolation](extensions/period/Direction.lean), [Gram](extensions/period/Gram.lean), [elimination](extensions/period/Bareiss.lean), [table](extensions/period/Table.lean), [decision](extensions/period/GramChoice.lean) | The finite test is proved correct, with exact integer division in the elimination and no nonzero assumption on the final determinant. |
| Intermediate bit sizes | [denominators](extensions/period/EntryPrice.lean), [Gram inputs](extensions/period/GramInputs.lean), [prefixes](extensions/period/TableBounds.lean), [word evaluation](extensions/period/WordCost.lean) | Short products, partial dot products, each computed table, conditional integer comparison on representatives and signed widths. |
| Corollary D.2 | [setup](extensions/period/SetupC.lean), [trace](extensions/period/TraceC.lean), [model](extensions/period/WorkPrice.lean), [total_bound](extensions/period/TotalC.lean) | Framed length, table updates, arithmetic routines and the specified cost function. The exponents here refer to the defined arithmetic charge. |
| Theorem D.3 | [top-level theorem](extensions/machine/MachineTime.lean), [device definitions](extensions/machine/Device.lean), [running-time statement](extensions/machine/records/MachineTime.txt) | A fixed program and absolute exponents precede all input quantifiers. Both tape models use the framed input including dimension. Only canonical inputs are covered. |
| Theorem D.4 | [all_inputs](extensions/total/AllInputs.lean), [binary comparison](extensions/total/BoundedField.lean), [validity](extensions/total/Validation.lean), [clocks](extensions/total/TotalTape.lean) | Raw bit strings, including empty and malformed inputs. Polynomial-time rejection of malformed strings. The exponent is existential. |
| Proposition D.5 | [zero input](extensions/total/ZeroSize.lean), [stack lower bound](extensions/total/WidthBarrier.lean) | Applies when one stack actually reaches the prescribed width. No general decision lower bound follows. |
| Theorem D.6 | [three generators](extensions/residue/Shears.lean), [law](extensions/residue/ShearSlow.lean), [interpolation](extensions/residue/Interpolate.lean), [list size](extensions/residue/BoxCost.lean), [general degree](extensions/residue/AnyDegree.lean) | Covers of the specified degree. The time consequence assumes a simultaneous marker per list member on one stack. |
| Lemma D.7 | [small modulus](extensions/residue/SmallMod.lean), [equivalence](extensions/residue/ModTest.lean) | Clear denominators over the integers. A modular failure need not involve a free pair of substitutions. |
| Theorem D.8 | [decision](extensions/residue/ModDecision.lean), [steps](extensions/residue/ReachStep.lean), [search](extensions/residue/ReachMatrix.lean), [registers](extensions/residue/ResidueLaw.lean), [payload](extensions/residue/Snapshot.lean) | Correctness on canonical inputs, one abstract reachability computation, register counts and a data encoding in Lean. The fourth-power estimate for this procedure is a paper proof. See Theorem D.10 for the verified machines. |
| Proposition D.9 | [counted scan](extensions/residue/ScanCost.lean) | Counts modulus queries on affirmative inputs for the stated sequential procedure. No decision lower bound is inferred. |
| Theorem D.10, all binary strings | [quartic_space](extensions/quartic/QuarticSpace.lean), [printed definitions](extensions/quartic/records/QuarticSpace.txt) | Both machines and one constant precede all inputs. Counts all input and visited cells. The time bound is exponential in the fourth-power space bound. |
| Theorem D.10, rational specialization | [rational_quartic](extensions/quartic/QuarticSpace.lean), [validation](extensions/quartic/VValidate.lean) | Reject malformed inputs. For positive dimension and a nonempty list, acceptance means journal subexponential growth and rejection means a free pair somewhere in the semigroup. |
| Theorem D.10, search | [requests](extensions/quartic/SlimGame.lean), [compiler](extensions/quartic/SlimCompiler.lean), [counter](extensions/quartic/CounterCompile.lean), [depth](extensions/quartic/CounterGame.lean) | Fixed binary words enumerate all triples. A right child reuses the frame. |
| Theorem D.10, arithmetic | [local widths](extensions/quartic/Thin.lean), [widening](extensions/quartic/VWiden.lean), [law](extensions/quartic/VLaw.lean), [generator comparison](extensions/quartic/VLeaf.lean) | Temporary precision for clearing denominators is charged once. |
| Theorem D.10, space | [bounded runs](extensions/space/HWRun.lean), [interpreter](extensions/quartic/CounterTree.lean), [hardware](extensions/quartic/QuarticHardware.lean) | Includes intermediate program configurations, initial data, all visits and both physical first-halt clocks. |
| Proposition D.11 | [time](extensions/quartic/WalkTimeJoint.lean), [cells](extensions/quartic/WalkCells.lean), [joint statement](extensions/quartic/records/WalkCells.txt) | Matching order for the specified program on one zero matrix in each dimension at least two. |
| Theorem E.1 | [cut](extensions/quartic/LocalCut.lean), [lift](extensions/quartic/LocalTest.lean), [probes](extensions/quartic/CutCover.lean), [growth_test](extensions/quartic/LocalFinite.lean) | Lean covers the free-pair criterion, finite tests and list bound given factorizations. The bit complexity analysis and the call to Beals's algorithm are on paper. |
| Proposition E.2 | [Seed.prune](extensions/rank/Prune.lean) | One deletion round using a degree-one table. |
| Theorem E.3 | [rank and length](extensions/rank/BridgeRank.lean), [counts](extensions/rank/BridgeTest.lean), [quick_correct](extensions/rank/BridgeFuel.lean) | All generators have bounded rank. The Boolean check takes factorizations as input. The fixed polynomial degree in the bit estimate is on paper. |
| Theorem E.4 | [charts](extensions/rank/RowCover.lean), [selector](extensions/rank/Seed.lean), [transfer](extensions/rank/SeedLaw.lean), [growth](extensions/rank/SeedTest.lean), [projection](extensions/rank/Observe.lean) | Seeded criterion and observable restrictions with given transitions. The square middle factor uses k² variables. The rectangular refinement and bit bound are on paper. |
| Proposition E.5 | [Fourier.rank_samples](extensions/rank/Fourier.lean) | The sign cube forces a list of at least q^m samples. The semigroup realizations and asymptotic conclusion are on paper. |
| Proposition F.1 | [Central.largest, annihilator, spanning](extensions/central/Central.lean) | Largest central ideal and linear criteria. The idempotent extraction and Example F.2 are on paper. |
| Theorem F.3 | [central_growth](extensions/central/LocalAlgebra.lean), [quotient](extensions/central/ActionProof.lean), [word argument](extensions/central/DetectFree.lean), [observation length](extensions/central/Silent.lean) | Actual quotient actions and journal growth with given padded factorizations. Coordinate construction and bit cost on paper. |
| Corollary F.4 | [Python action](algorithm/action_split.py), [combined decision](algorithm/central_growth.py) | The bit bound and group algorithm are on paper. [Residual.finite_test](extensions/central/Residual.lean) is an independent auxiliary lemma for linear matrix outputs. |
| Proposition F.5 | [collision](extensions/central/MonoRows.lean), [deletion](extensions/central/SparseTest.lean) | Degree-two homogeneous table, allowing zero rows. Symmetric-array implementation and Proposition F.6 are on paper. |
| Lemma F.7 | [BlockTensor.combine and no_free](extensions/structured/BlockTensor.lean) | Direct products, Kronecker products, and the row sparse first factor. |
| Theorem F.8 | [GenericRows.no_free](extensions/structured/GenericRows.lean), [Hidden.sparse_iff and prune](extensions/structured/Hidden.lean), [Projective.prune](extensions/structured/ProjectiveCut.lean) | Given similarities for scalar entries and given scalar models. Block assembly, symbolic existence and bit cost are paper arguments. |
| Proposition F.9 | [Rational form test](algorithm/hidden_basis.py) | Separating spectrum and eigenbasis argument on paper. |
| Proposition F.10 | [Compressed.model and exclude](extensions/structured/CompressedCut.lean), [Projective.certify](extensions/structured/ProjectiveSpan.lean) | Finite-length tests by inverse transport per rectangular block and by the uncompressed tensor. The queues, simultaneous block-row check and bit costs are separate. |
| Corollary F.11 | [Projective.recover](extensions/structured/ProjectiveRecover.lean), [Projective.observed](extensions/structured/ProjectiveCut.lean) | Right ratios at fixed H and lifting observations. The overlap search, other recovery rules and group algorithm are on paper. |
| Proposition F.12 | [Examples](algorithm/check_structural.py) | Infinite families and limitations are paper proofs. Samples only check implementations. |
| Appendix H | [adjoint action](algorithm/adjoint.py), [finite action](algorithm/finite_action.py), [factorization](algorithm/split_exact.py) | Mathematical proof and exact Python reference implementation. No Lean implementation or time certificate for this group algorithm. |

For the arithmetic charge read [the recorded declarations](extensions/period/records/TotalC.txt) and [the dependency paths](extensions/period/records/paths.json). The [Python implementation](algorithm/exact_growth.py) is a separate program.

The [tape proof](extensions/machine/records/paths.json) passes through the [queue invariant](extensions/machine/Queue.lean), the [integral change of generators](extensions/machine/Integral.lean), the [Gram table](extensions/machine/Ask.lean) and [pair evaluation](extensions/machine/PairTest.lean). An output of zero asserts existence of a free pair and does not return its generators. The proof gives no concrete value for the exponent of input length.

For arbitrary strings see the [printed theorem](extensions/total/records/AllInputs.txt), [device definition](extensions/total/records/GuardDevices.txt) and [dependency paths](extensions/total/records/paths.json). The separate validator is polynomial on every string. The bound for the entire decision problem still includes the dimension on valid inputs.

The [combined audit](extensions/residue/records/paths.json) checks that the calculation of the new Boolean verdict does not invoke the homogeneous basis or the expanded identity. Its correctness proof separately uses the bound on representatives. The Python checker for individual failures has no extraction claim.

The [tape audit](extensions/structured/records/paths.json) checks the search semantics and physical devices separately. The cumulative run includes the prior modules. It does not count the separate historical module.

## Additional native checks

The [manuscript check](checks/ManuscriptCheck.lean) imports the combined build. Its [transcript](checks/ManuscriptCheck.txt) prints the main definitions and 35 individual [axiom reports](checks/ManuscriptAxioms.txt). The following four proofs were compiled by native Lean separately from the two-checker replay.

| Paper location | Entry point | Statement |
|---|---|---|
| Theorem B | `BodyCheck.matrix_on_S` | Three conditions on an explicitly given semigroup generated by a nonempty finite family over any field. |
| Theorem C | `BodyCheck.rational_pipeline` | The same bit is returned by both machines on the same canonical input. It equals the finite verdict and recognizes the growth predicate and the identity. In the signature, `s` counts generators and `u.length` counts input bits. |
| Proposition 6.1 | `BodyCheck.local_theoremC_word` | Local subexponential growth is equivalent to the identity with `WG.Uniform.pair d` for rational matrices. |
| Theorem 6.2 | `BodyCheck.countable_bases` | Both spaces in the constructions over a field have bases indexed by the natural numbers. |

[Reproduction steps](README.md#reproduce-the-checks)
