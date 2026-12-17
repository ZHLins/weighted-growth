# Statements and proof locations

Read the [principal definitions and signatures](checks/MainResults.txt) alongside the [78 selected axiom reports](verification/native/main-axioms.txt). Line numbers refer to this source snapshot. The identifier remains the primary key. Each entry below was checked against the replayed names. T marks theorems and D marks definitions or other declarations.

| Paper location | Entry point and scope |
|---|---|
| Theorem A and Section 2 | [Arbitrary rates](lean/WeightedGrowth.lean#L36519), [shared heavy list](lean/WeightedGrowth.lean#L36073), [rate comparison](lean/WeightedGrowth.lean#L36264), [minimum-cost reduction](lean/WeightedGrowth.lean#L36429) and [zero rate](lean/WeightedGrowth.lean#L32576). The formal proofs use profiles. |
| Section 3 | [Ideal transfer](lean/WeightedGrowth.lean#L32527) and [sequence property](lean/WeightedGrowth.lean#L32607). For the equivalence see [direct coding](lean/WeightedGrowth.lean#L33626) and [shell repair](lean/History.lean#L7608). |
| Theorem B | [Matrix statement](lean/WeightedGrowth.lean#L17416) with [ball, free pair and law](lean/WeightedGrowth.lean#L17232). See also the [journal predicate](lean/WeightedGrowth.lean#L31796) and [theorem for an explicit semigroup](lean/WeightedGrowth.lean#L32049). |
| Section 4 | [Positive dichotomy](lean/WeightedGrowth.lean#L14040), [spectral construction](lean/WeightedGrowth.lean#L17031) and [local-to-global step](lean/WeightedGrowth.lean#L13982). The exposition follows this route. See the detailed map below. |
| Section 5 | [Transport](lean/WeightedGrowth.lean#L6435), [finite-width bounds](lean/WeightedGrowth.lean#L6721), [rank descent](lean/WeightedGrowth.lean#L6810) and [matrix instantiation](lean/WeightedGrowth.lean#L8079). The explicit binomial width is checked in Further.lean. |
| Theorem C and Section 6 | [Rational law and basis verdict](lean/WeightedGrowth.lean#L19690), [left extensions](lean/WeightedGrowth.lean#L19021), [test counts](lean/WeightedGrowth.lean#L20031) and [agreement with the timed program](lean/WeightedGrowth.lean#L23126). |
| Section 7 | [Commuting squares](lean/WeightedGrowth.lean#L36889), [fixed word](lean/WeightedGrowth.lean#L37069), [finite certificate](lean/WeightedGrowth.lean#L193), [lower bound](lean/WeightedGrowth.lean#L37288), [minimum length](lean/WeightedGrowth.lean#L37341), [two-step test](lean/WeightedGrowth.lean#L37596) and [failure for length one](lean/WeightedGrowth.lean#L37628). The separate scan count is checked in Further.lean. |
| Section 8 | [Canonical input bounds](lean/WeightedGrowth.lean#L31345) and [all-input validation](lean/WeightedGrowth.lean#L34489) are distinct guarantees. |
| Examples 2.3 and 2.4 | [WG.Sparse.example23](lean/Further.lean#L314), [WG.LocalTree.example24](lean/Further.lean#L749), [WG.LocalTree.rateWitness](lean/Further.lean#L2023) |
| Lemma 5.1 | [WG.Width.matrix](lean/Further.lean#L1033), [WG.Width.cauchyBinet](lean/Further.lean#L808) |
| Proposition 6.1 | [WG.FGWord.zeroCase](lean/Further.lean#L1481), [WG.FGWord.primeCase](lean/Further.lean#L1491), [WG.FGWord.Conclusion](lean/Further.lean#L1437), [WG.FGWord.proposition61](lean/Further.lean#L1499) |
| Lemma 6.2 | [WG.Many.representatives](lean/Further.lean#L1616) |
| Lemma 7.1 | [WG.RankDeletion.sets](lean/Further.lean#L1702), [WG.RankDeletion.deleteLow](lean/Further.lean#L1748), [WG.RankDeletion.deleteGrowth](lean/Further.lean#L1787) |
| After Proposition 7.3 | [WG.Scan.run](lean/Further.lean#L1869), [WG.Scan.threeScans](lean/Further.lean#L1999) |

## Section 4, proof by proof

The following entries identify the formal steps. Some rows combine several statements or specialize an abstract result. The paper uses ordinary matrix notation. The development uses representations, conjugation on spans and field extensions. The auxiliary formulation in prose can differ from the precise signature of an individual Lean lemma.

| Number | Argument | Lean sources |
|---|---|---|
| 4.1 | Roots of unity | [WG.Spectrum.generatedField](lean/WeightedGrowth.lean#L12322), [WG.FGWord.constants](lean/Further.lean#L1065), [WG.FGWord.transfer](lean/Further.lean#L1198), [WG.FGWord.zeroDvd](lean/Further.lean#L1146), [WG.FGWord.finiteKill](lean/Further.lean#L1179) |
| 4.2 | Translations and finite image | [WG.Forward.vanish](lean/WeightedGrowth.lean#L14997), [WG.Forward.finiteValues](lean/WeightedGrowth.lean#L15081), [WG.Sample.charIndex](lean/WeightedGrowth.lean#L13165) |
| 4.3 | Unipotent action and central kernel | [WG.Uni.centralKernel](lean/WeightedGrowth.lean#L12991) |
| 4.4 | Triangular span and conjugation | [WG.Hull.upperBasis](lean/WeightedGrowth.lean#L12792), [WG.Step.liftLoc](lean/WeightedGrowth.lean#L13644), [WG.Step.spanAdj](lean/WeightedGrowth.lean#L13738), [WG.Step.external](lean/WeightedGrowth.lean#L13758) |
| 4.5 | Positive generators after restriction | [WG.Forward.common](lean/WeightedGrowth.lean#L14358), [WG.Forward.fraction](lean/WeightedGrowth.lean#L14400), [WG.Forward.descend](lean/WeightedGrowth.lean#L14420) |
| 4.6 | Affine images | [WG.Forward.affine](lean/WeightedGrowth.lean#L14565) |
| 4.7 | Triangular representations | [WG.Forward.upper](lean/WeightedGrowth.lean#L14914), [WG.Forward.upperBasis](lean/WeightedGrowth.lean#L14922) |
| 4.8 | Absolute value separating a nontorsion element | [WG.Value.detectComplete](lean/WeightedGrowth.lean#L16851) |
| 4.9 | Rank-one limit and finite orbit | [WG.Forward.rankOneOrbitBound](lean/WeightedGrowth.lean#L15846) |
| 4.10 | Irreducible constituents | [WG.Forward.eigenOrRatio](lean/WeightedGrowth.lean#L16115), [WG.Forward.spectral](lean/WeightedGrowth.lean#L17031), [WG.Forward.exclude](lean/WeightedGrowth.lean#L16143) |
| 4.11 | Finite invertible case | [WG.Forward.triangular](lean/WeightedGrowth.lean#L15465), [WG.Forward.linear](lean/WeightedGrowth.lean#L16166), [WG.Forward.finiteCase](lean/WeightedGrowth.lean#L17063) |
| 4.12 | Passage from finitely generated subgroups | [WG.Hull.stabilize](lean/WeightedGrowth.lean#L11996), [WG.Passage.powerControl](lean/WeightedGrowth.lean#L13867), [WG.Passage.onHull](lean/WeightedGrowth.lean#L13923), [WG.Passage.locallyVirtual](lean/WeightedGrowth.lean#L13982) |
| 4.13 | Positive semigroups of arbitrary size | [WG.Passage.localFinite](lean/WeightedGrowth.lean#L12128), [WG.Passage.localToGlobal](lean/WeightedGrowth.lean#L13997), [WG.Passage.invertibleOfFinite](lean/WeightedGrowth.lean#L14001), [WG.Forward.finiteCase](lean/WeightedGrowth.lean#L17063), [WG.Rate.rateEquality](lean/WeightedGrowth.lean#L36519) |
| 4.14 | Interpolation with multiplicities | [WG.Power.twoRoots](lean/WeightedGrowth.lean#L17695), [WG.Power.improve](lean/WeightedGrowth.lean#L17800), [WG.Power.inSpan](lean/WeightedGrowth.lean#L17890), [WG.FGWord.frobeniusSpan](lean/Further.lean#L1244) |
| 4.15 | Commutators and simultaneous swaps | [WG.Power.stricter](lean/WeightedGrowth.lean#L17947), [WG.Power.commuteStep](lean/WeightedGrowth.lean#L18004), [WG.Power.spanSwaps](lean/WeightedGrowth.lean#L18025), [WG.Power.coordinateSwaps](lean/WeightedGrowth.lean#L18075), [WG.FGWord.groupSwaps](lean/Further.lean#L1314) |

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

## Supplemental statements in Section 4

[LocalEquivalence.matrix413](audit/LocalEquivalence.lean) quantifies over a subsemigroup of GL in universe zero with no generation condition on the subsemigroup. The field hypothesis is WG.Passage.GeneratedField. The forward implication uses the finite result and WG.Passage.localToGlobal. The converse uses a positive law. See the [printed types](audit/extra/LocalEquivalence.txt).

[FieldBoundary.test](audit/FieldBoundary.lean) shows that every finitely generated subgroup of GL over the algebraic closure of the field of two elements in dimension two is virtually nilpotent, while the whole group is not. FieldBoundary.finiteWords gives finiteness, FieldBoundary.noPair rules out a free pair, and FieldBoundary.field_not_fg verifies the failed field hypothesis. See the [printed types](audit/extra/FieldBoundary.txt).
