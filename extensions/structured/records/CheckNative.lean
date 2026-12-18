import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.FieldTheory.PrimeField
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finsupp.Single
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Lean.Elab.Command
import Lean.Replay
open Lean in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
run_cmd do
  let base := (← getEnv).toKernelEnv
  let trust := base.header.trustLevel
  unless trust == 0 do throwError "kernel trust level {trust} is not zero"
  for nm in [`Lean4Lean.ptrEqExpr_eq, `Lean4Lean.ptrEqConstantInfo_eq] do
    if (base.find? nm).isSome then throwError "checker-specific assertion in target environment"
  let key := `OutsideProbeCert
  let probe := fun (e : Expr) => ConstantInfo.thmInfo {
    name := key, levelParams := [], type := mkConst ``True, value := e
  }
  let checkProbe := fun (e : Expr) => do
    let db : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert key (probe e)
    let env ← base.replay db
    return (env.find? key).isSome
  unless ← checkProbe (mkConst ``True.intro) do throwError "calibration theorem was not accepted"
  let rejected ← try
    let _ ← checkProbe (mkConst ``Nat.zero)
    pure false
  catch _ =>
    pure true
  unless rejected do throwError "ill-typed theorem accepted"
  logInfo m!"control: accepted True.intro, rejected Nat.zero at target True, trust {trust}"
  let (data, _region) ← readModuleData "WeightedGrowth.olean"
  let (added, _more) ← readModuleData "Further.olean"
  let (loc, _r3) ← readModuleData "LocalEquivalence.olean"
  let (edge, _r4) ← readModuleData "FieldBoundary.olean"
  let (ext4, _regionExt4) ← readModuleData "ConstantBounds.olean"
  let (ext5, _regionExt5) ← readModuleData "InfiniteConstants.olean"
  let (ext6, _regionExt6) ← readModuleData "LocalCriterion.olean"
  let (ext7, _regionExt7) ← readModuleData "RestrictScalars.olean"
  let (ext8, _regionExt8) ← readModuleData "TorsionObstruction.olean"
  let (ext9, _regionExt9) ← readModuleData "FieldCriterion.olean"
  let (ext10, _regionExt10) ← readModuleData "AffineReal.olean"
  let (ext11, _regionExt11) ← readModuleData "AffineSeparation.olean"
  let (ext12, _regionExt12) ← readModuleData "FiniteBalls.olean"
  let (ext13, _regionExt13) ← readModuleData "RealBoundary.olean"
  let (ext14, _regionExt14) ← readModuleData "RealTwo.olean"
  let (ext15, _regionExt15) ← readModuleData "FreeReal.olean"
  let (ext16, _regionExt16) ← readModuleData "Threshold.olean"
  let (ext17, _regionExt17) ← readModuleData "EqualityQueries.olean"
  let (ext18, _regionExt18) ← readModuleData "PrimeWindow.olean"
  let (ext19, _regionExt19) ← readModuleData "PrimeExample.olean"
  let (ext20, _regionExt20) ← readModuleData "RunPolynomial.olean"
  let (ext21, _regionExt21) ← readModuleData "BlockLaw.olean"
  let (ext22, _regionExt22) ← readModuleData "CyclotomicCount.olean"
  let (ext23, _regionExt23) ← readModuleData "FieldBlock.olean"
  let (ext24, _regionExt24) ← readModuleData "RunPolynomialLength.olean"
  let (ext25, _regionExt25) ← readModuleData "RunPolynomialCertificates.olean"
  let (ext26, _regionExt26) ← readModuleData "CyclotomicExact.olean"
  let (ext27, _regionExt27) ← readModuleData "RecoverValue.olean"
  let (ext28, _regionExt28) ← readModuleData "AllOrders.olean"
  let (ext29, _regionExt29) ← readModuleData "ShiftLaw.olean"
  let (ext30, _regionExt30) ← readModuleData "RunPolynomialTail.olean"
  let (ext31, _regionExt31) ← readModuleData "RationalLength.olean"
  let (ext32, _regionExt32) ← readModuleData "PrimeProducts.olean"
  let (ext33, _regionExt33) ← readModuleData "JordanMoves.olean"
  let (ext34, _regionExt34) ← readModuleData "JordanRead.olean"
  let (ext35, _regionExt35) ← readModuleData "MultipleRoots.olean"
  let (ext36, _regionExt36) ← readModuleData "JordanSlow.olean"
  let (ext37, _regionExt37) ← readModuleData "FullLength.olean"
  let (ext38, _regionExt38) ← readModuleData "Budget.olean"
  let (ext39, _regionExt39) ← readModuleData "TowerMoves.olean"
  let (ext40, _regionExt40) ← readModuleData "TowerSlow.olean"
  let (ext41, _regionExt41) ← readModuleData "TowerRead.olean"
  let (ext42, _regionExt42) ← readModuleData "OrderSum.olean"
  let (ext43, _regionExt43) ← readModuleData "OrderCertificates.olean"
  let (ext44, _regionExt44) ← readModuleData "DepthCompare.olean"
  let (ext45, _regionExt45) ← readModuleData "TowerBound.olean"
  let (ext46, _regionExt46) ← readModuleData "TransferLaw.olean"
  let (ext47, _regionExt47) ← readModuleData "CharZeroLength.olean"
  let (ext48, _regionExt48) ← readModuleData "CubicGain.olean"
  let (ext49, _regionExt49) ← readModuleData "DepthSize.olean"
  let (ext50, _regionExt50) ← readModuleData "BoxPairs.olean"
  let (ext51, _regionExt51) ← readModuleData "Collision.olean"
  let (ext52, _regionExt52) ← readModuleData "PairMoment.olean"
  let (ext53, _regionExt53) ← readModuleData "DyadicSum.olean"
  let (ext54, _regionExt54) ← readModuleData "HeavyPairs.olean"
  let (ext55, _regionExt55) ← readModuleData "NearQuartic.olean"
  let (ext56, _regionExt56) ← readModuleData "ShortPower.olean"
  let (ext57, _regionExt57) ← readModuleData "ExpUpper.olean"
  let (ext58, _regionExt58) ← readModuleData "ShortC.olean"
  let (ext59, _regionExt59) ← readModuleData "PathTest.olean"
  let (ext60, _regionExt60) ← readModuleData "LocalGrowth.olean"
  let (ext61, _regionExt61) ← readModuleData "AllDimensions.olean"
  let (ext62, _regionExt62) ← readModuleData "GoodWords.olean"
  let (ext63, _regionExt63) ← readModuleData "SquareFree.olean"
  let (ext64, _regionExt64) ← readModuleData "WordAction.olean"
  let (ext65, _regionExt65) ← readModuleData "LocalAction.olean"
  let (ext66, _regionExt66) ← readModuleData "InfiniteBound.olean"
  let (ext67, _regionExt67) ← readModuleData "BinaryCore.olean"
  let (ext68, _regionExt68) ← readModuleData "BinaryAction.olean"
  let (ext69, _regionExt69) ← readModuleData "BinaryBound.olean"
  let (ext70, _regionExt70) ← readModuleData "FCSubgroup.olean"
  let (ext71, _regionExt71) ← readModuleData "Cheap.olean"
  let (ext72, _regionExt72) ← readModuleData "FCRate.olean"
  let (ext73, _regionExt73) ← readModuleData "FCLarge.olean"
  let (ext74, _regionExt74) ← readModuleData "LampGroup.olean"
  let (ext75, _regionExt75) ← readModuleData "LampFinite.olean"
  let (ext76, _regionExt76) ← readModuleData "LampCount.olean"
  let (ext77, _regionExt77) ← readModuleData "LampRate.olean"
  let (ext78, _regionExt78) ← readModuleData "FiniteSpace.olean"
  let (ext79, _regionExt79) ← readModuleData "EverySpace.olean"
  let (ext80, _regionExt80) ← readModuleData "Characterization.olean"
  let (ext81, _regionExt81) ← readModuleData "Stable.olean"
  let (ext82, _regionExt82) ← readModuleData "QuadStable.olean"
  let (ext83, _regionExt83) ← readModuleData "QuadSyntax.olean"
  let (ext84, _regionExt84) ← readModuleData "BudgetPower.olean"
  let (ext85, _regionExt85) ← readModuleData "BudgetLower.olean"
  let (ext86, _regionExt86) ← readModuleData "LiftBudget.olean"
  let (ext87, _regionExt87) ← readModuleData "Prices.olean"
  let (ext88, _regionExt88) ← readModuleData "PrimitiveAuto.olean"
  let (ext89, _regionExt89) ← readModuleData "OrbitAuto.olean"
  let (ext90, _regionExt90) ← readModuleData "Periods.olean"
  let (ext91, _regionExt91) ← readModuleData "PrimeOrbit.olean"
  let (ext92, _regionExt92) ← readModuleData "RatioLower.olean"
  let (ext93, _regionExt93) ← readModuleData "SharpRatio.olean"
  let (ext94, _regionExt94) ← readModuleData "UnitChain.olean"
  let (ext95, _regionExt95) ← readModuleData "UnitCount.olean"
  let (ext96, _regionExt96) ← readModuleData "OrbitCard.olean"
  let (ext97, _regionExt97) ← readModuleData "RootAction.olean"
  let (ext98, _regionExt98) ← readModuleData "OrbitMeet.olean"
  let (ext99, _regionExt99) ← readModuleData "Commute.olean"
  let (ext100, _regionExt100) ← readModuleData "SharpPower.olean"
  let (ext101, _regionExt101) ← readModuleData "Once.olean"
  let (ext102, _regionExt102) ← readModuleData "FastC.olean"
  let (ext103, _regionExt103) ← readModuleData "Charges.olean"
  let (ext104, _regionExt104) ← readModuleData "HeightFloor.olean"
  let (ext105, _regionExt105) ← readModuleData "LeastOrder.olean"
  let (ext106, _regionExt106) ← readModuleData "Affine.olean"
  let (ext107, _regionExt107) ← readModuleData "Scaling.olean"
  let (ext108, _regionExt108) ← readModuleData "ReducedOrder.olean"
  let (ext109, _regionExt109) ← readModuleData "MinorHeight.olean"
  let (ext110, _regionExt110) ← readModuleData "BiDegree.olean"
  let (ext111, _regionExt111) ← readModuleData "HomSpace.olean"
  let (ext112, _regionExt112) ← readModuleData "HomSelect.olean"
  let (ext113, _regionExt113) ← readModuleData "HomTransfer.olean"
  let (ext114, _regionExt114) ← readModuleData "HomBasis.olean"
  let (ext115, _regionExt115) ← readModuleData "Gram.olean"
  let (ext116, _regionExt116) ← readModuleData "GramBits.olean"
  let (ext117, _regionExt117) ← readModuleData "GramInputs.olean"
  let (ext118, _regionExt118) ← readModuleData "Direction.olean"
  let (ext119, _regionExt119) ← readModuleData "Bareiss.olean"
  let (ext120, _regionExt120) ← readModuleData "BareissGram.olean"
  let (ext121, _regionExt121) ← readModuleData "Table.olean"
  let (ext122, _regionExt122) ← readModuleData "RewordStep.olean"
  let (ext123, _regionExt123) ← readModuleData "TableBounds.olean"
  let (ext124, _regionExt124) ← readModuleData "WordCost.olean"
  let (ext125, _regionExt125) ← readModuleData "GramChoice.olean"
  let (ext126, _regionExt126) ← readModuleData "TraceC.olean"
  let (ext127, _regionExt127) ← readModuleData "EntryPrice.olean"
  let (ext128, _regionExt128) ← readModuleData "SetupC.olean"
  let (ext129, _regionExt129) ← readModuleData "WorkPrice.olean"
  let (ext130, _regionExt130) ← readModuleData "TotalC.olean"
  let (ext131, _regionExt131) ← readModuleData "Device.olean"
  let (ext132, _regionExt132) ← readModuleData "Cost.olean"
  let (ext133, _regionExt133) ← readModuleData "DimTape.olean"
  let (ext134, _regionExt134) ← readModuleData "Control.olean"
  let (ext135, _regionExt135) ← readModuleData "Loop.olean"
  let (ext136, _regionExt136) ← readModuleData "Pairing.olean"
  let (ext137, _regionExt137) ← readModuleData "Iter.olean"
  let (ext138, _regionExt138) ← readModuleData "Branch.olean"
  let (ext139, _regionExt139) ← readModuleData "Unary.olean"
  let (ext140, _regionExt140) ← readModuleData "Choose.olean"
  let (ext141, _regionExt141) ← readModuleData "AddTape.olean"
  let (ext142, _regionExt142) ← readModuleData "Length.olean"
  let (ext143, _regionExt143) ← readModuleData "Multiply.olean"
  let (ext144, _regionExt144) ← readModuleData "SubTape.olean"
  let (ext145, _regionExt145) ← readModuleData "DivTape.olean"
  let (ext146, _regionExt146) ← readModuleData "FixedBits.olean"
  let (ext147, _regionExt147) ← readModuleData "BinTape.olean"
  let (ext148, _regionExt148) ← readModuleData "GcdTape.olean"
  let (ext149, _regionExt149) ← readModuleData "ZCode.olean"
  let (ext150, _regionExt150) ← readModuleData "Signed.olean"
  let (ext151, _regionExt151) ← readModuleData "Collection.olean"
  let (ext152, _regionExt152) ← readModuleData "GridTape.olean"
  let (ext153, _regionExt153) ← readModuleData "MatrixCode.olean"
  let (ext154, _regionExt154) ← readModuleData "TableTape.olean"
  let (ext155, _regionExt155) ← readModuleData "MatrixOps.olean"
  let (ext156, _regionExt156) ← readModuleData "Ask.olean"
  let (ext157, _regionExt157) ← readModuleData "Front.olean"
  let (ext158, _regionExt158) ← readModuleData "Dimension.olean"
  let (ext159, _regionExt159) ← readModuleData "ReadTape.olean"
  let (ext160, _regionExt160) ← readModuleData "InputFields.olean"
  let (ext161, _regionExt161) ← readModuleData "Integral.olean"
  let (ext162, _regionExt162) ← readModuleData "Queue.olean"
  let (ext163, _regionExt163) ← readModuleData "Enqueue.olean"
  let (ext164, _regionExt164) ← readModuleData "Selection.olean"
  let (ext165, _regionExt165) ← readModuleData "InputMatrices.olean"
  let (ext166, _regionExt166) ← readModuleData "PairTest.olean"
  let (ext167, _regionExt167) ← readModuleData "Finish.olean"
  let (ext168, _regionExt168) ← readModuleData "MachineTime.olean"
  let (ext169, _regionExt169) ← readModuleData "EatBits.olean"
  let (ext170, _regionExt170) ← readModuleData "GoodInput.olean"
  let (ext171, _regionExt171) ← readModuleData "BodyCheck.olean"
  let (ext172, _regionExt172) ← readModuleData "SizeFloor.olean"
  let (ext173, _regionExt173) ← readModuleData "GuardDevices.olean"
  let (ext174, _regionExt174) ← readModuleData "BoundedField.olean"
  let (ext175, _regionExt175) ← readModuleData "Validation.olean"
  let (ext176, _regionExt176) ← readModuleData "TotalTape.olean"
  let (ext177, _regionExt177) ← readModuleData "AllInputs.olean"
  let (ext178, _regionExt178) ← readModuleData "ZeroSize.olean"
  let (ext179, _regionExt179) ← readModuleData "WidthBarrier.olean"
  let (ext180, _regionExt180) ← readModuleData "Interpolate.olean"
  let (ext181, _regionExt181) ← readModuleData "ShearDef.olean"
  let (ext182, _regionExt182) ← readModuleData "ShearCore.olean"
  let (ext183, _regionExt183) ← readModuleData "Shears.olean"
  let (ext184, _regionExt184) ← readModuleData "ShearSlow.olean"
  let (ext185, _regionExt185) ← readModuleData "BoxSize.olean"
  let (ext186, _regionExt186) ← readModuleData "BoxCost.olean"
  let (ext187, _regionExt187) ← readModuleData "SmallMod.olean"
  let (ext188, _regionExt188) ← readModuleData "HalfReach.olean"
  let (ext189, _regionExt189) ← readModuleData "ReachSpace.olean"
  let (ext190, _regionExt190) ← readModuleData "ReachCode.olean"
  let (ext191, _regionExt191) ← readModuleData "ReachStep.olean"
  let (ext192, _regionExt192) ← readModuleData "ReachState.olean"
  let (ext193, _regionExt193) ← readModuleData "ReachTime.olean"
  let (ext194, _regionExt194) ← readModuleData "SpaceBits.olean"
  let (ext195, _regionExt195) ← readModuleData "CombinedSpace.olean"
  let (ext196, _regionExt196) ← readModuleData "Snapshot.olean"
  let (ext197, _regionExt197) ← readModuleData "ReachMatrix.olean"
  let (ext198, _regionExt198) ← readModuleData "ResidueLaw.olean"
  let (ext199, _regionExt199) ← readModuleData "ModTest.olean"
  let (ext200, _regionExt200) ← readModuleData "ModDecision.olean"
  let (ext201, _regionExt201) ← readModuleData "ScanCost.olean"
  let (ext202, _regionExt202) ← readModuleData "AnyDegree.olean"
  let (ext203, _regionExt203) ← readModuleData "HWRun.olean"
  let (ext204, _regionExt204) ← readModuleData "HWPath.olean"
  let (ext205, _regionExt205) ← readModuleData "HWBasic.olean"
  let (ext206, _regionExt206) ← readModuleData "HWCompile.olean"
  let (ext207, _regionExt207) ← readModuleData "HWGuard.olean"
  let (ext208, _regionExt208) ← readModuleData "HWPoly.olean"
  let (ext209, _regionExt209) ← readModuleData "HWBlank.olean"
  let (ext210, _regionExt210) ← readModuleData "HWCapacity.olean"
  let (ext211, _regionExt211) ← readModuleData "HWCells.olean"
  let (ext212, _regionExt212) ← readModuleData "HWOccupied.olean"
  let (ext213, _regionExt213) ← readModuleData "HWTime.olean"
  let (ext214, _regionExt214) ← readModuleData "ModCode.olean"
  let (ext215, _regionExt215) ← readModuleData "ModArith.olean"
  let (ext216, _regionExt216) ← readModuleData "ModSlice.olean"
  let (ext217, _regionExt217) ← readModuleData "ModDecode.olean"
  let (ext218, _regionExt218) ← readModuleData "LawExponent.olean"
  let (ext219, _regionExt219) ← readModuleData "LawTape.olean"
  let (ext220, _regionExt220) ← readModuleData "LeafTape.olean"
  let (ext221, _regionExt221) ← readModuleData "ModBounds.olean"
  let (ext222, _regionExt222) ← readModuleData "ModParam.olean"
  let (ext223, _regionExt223) ← readModuleData "TreeCode.olean"
  let (ext224, _regionExt224) ← readModuleData "TreeTape.olean"
  let (ext225, _regionExt225) ← readModuleData "GameTree.olean"
  let (ext226, _regionExt226) ← readModuleData "GameTape.olean"
  let (ext227, _regionExt227) ← readModuleData "SpaceDispatch.olean"
  let (ext228, _regionExt228) ← readModuleData "SearchProblem.olean"
  let (ext229, _regionExt229) ← readModuleData "SearchSound.olean"
  let (ext230, _regionExt230) ← readModuleData "SearchKeys.olean"
  let (ext231, _regionExt231) ← readModuleData "SearchStep.olean"
  let (ext232, _regionExt232) ← readModuleData "SearchCompiler.olean"
  let (ext233, _regionExt233) ← readModuleData "MultiSpace.olean"
  let (ext234, _regionExt234) ← readModuleData "STFixed.olean"
  let (ext235, _regionExt235) ← readModuleData "STCycle.olean"
  let (ext236, _regionExt236) ← readModuleData "STSafe.olean"
  let (ext237, _regionExt237) ← readModuleData "STTotal.olean"
  let (ext238, _regionExt238) ← readModuleData "PolySpace.olean"
  let (ext239, _regionExt239) ← readModuleData "Thin.olean"
  let (ext240, _regionExt240) ← readModuleData "SlimGame.olean"
  let (ext241, _regionExt241) ← readModuleData "Lin.olean"
  let (ext242, _regionExt242) ← readModuleData "VPair.olean"
  let (ext243, _regionExt243) ← readModuleData "VScan.olean"
  let (ext244, _regionExt244) ← readModuleData "VRead.olean"
  let (ext245, _regionExt245) ← readModuleData "VUnary.olean"
  let (ext246, _regionExt246) ← readModuleData "VBudget.olean"
  let (ext247, _regionExt247) ← readModuleData "VGrid.olean"
  let (ext248, _regionExt248) ← readModuleData "VBinDiv.olean"
  let (ext249, _regionExt249) ← readModuleData "VBinSub.olean"
  let (ext250, _regionExt250) ← readModuleData "VBin.olean"
  let (ext251, _regionExt251) ← readModuleData "VGcd.olean"
  let (ext252, _regionExt252) ← readModuleData "VSigned.olean"
  let (ext253, _regionExt253) ← readModuleData "VExponent.olean"
  let (ext254, _regionExt254) ← readModuleData "VValidate.olean"
  let (ext255, _regionExt255) ← readModuleData "VOps.olean"
  let (ext256, _regionExt256) ← readModuleData "VMod.olean"
  let (ext257, _regionExt257) ← readModuleData "VLaw.olean"
  let (ext258, _regionExt258) ← readModuleData "VDraw.olean"
  let (ext259, _regionExt259) ← readModuleData "VLeaf.olean"
  let (ext260, _regionExt260) ← readModuleData "VParam.olean"
  let (ext261, _regionExt261) ← readModuleData "VWiden.olean"
  let (ext262, _regionExt262) ← readModuleData "SlimKeys.olean"
  let (ext263, _regionExt263) ← readModuleData "SlimStep.olean"
  let (ext264, _regionExt264) ← readModuleData "CounterTree.olean"
  let (ext265, _regionExt265) ← readModuleData "CounterGame.olean"
  let (ext266, _regionExt266) ← readModuleData "CounterBasis.olean"
  let (ext267, _regionExt267) ← readModuleData "CounterCompile.olean"
  let (ext268, _regionExt268) ← readModuleData "SlimCompiler.olean"
  let (ext269, _regionExt269) ← readModuleData "QuarticHardware.olean"
  let (ext270, _regionExt270) ← readModuleData "QuarticRoute.olean"
  let (ext271, _regionExt271) ← readModuleData "QuarticDispatch.olean"
  let (ext272, _regionExt272) ← readModuleData "QuarticSpace.olean"
  let (ext273, _regionExt273) ← readModuleData "CounterWitness.olean"
  let (ext274, _regionExt274) ← readModuleData "CounterProof.olean"
  let (ext275, _regionExt275) ← readModuleData "RootWitness.olean"
  let (ext276, _regionExt276) ← readModuleData "WalkTime.olean"
  let (ext277, _regionExt277) ← readModuleData "WalkTimeHW.olean"
  let (ext278, _regionExt278) ← readModuleData "WalkTimeBound.olean"
  let (ext279, _regionExt279) ← readModuleData "WalkTimeSum.olean"
  let (ext280, _regionExt280) ← readModuleData "WalkTimeDeep.olean"
  let (ext281, _regionExt281) ← readModuleData "WalkTimeJoint.olean"
  let (ext282, _regionExt282) ← readModuleData "WalkCells.olean"
  let (ext283, _regionExt283) ← readModuleData "LocalCut.olean"
  let (ext284, _regionExt284) ← readModuleData "LocalTest.olean"
  let (ext285, _regionExt285) ← readModuleData "CutCover.olean"
  let (ext286, _regionExt286) ← readModuleData "LocalFinite.olean"
  let (ext287, _regionExt287) ← readModuleData "Bridge.olean"
  let (ext288, _regionExt288) ← readModuleData "BridgeSelect.olean"
  let (ext289, _regionExt289) ← readModuleData "BridgeRank.olean"
  let (ext290, _regionExt290) ← readModuleData "BridgeTest.olean"
  let (ext291, _regionExt291) ← readModuleData "BridgeFuel.olean"
  let (ext292, _regionExt292) ← readModuleData "RowCover.olean"
  let (ext293, _regionExt293) ← readModuleData "Seed.olean"
  let (ext294, _regionExt294) ← readModuleData "SeedLaw.olean"
  let (ext295, _regionExt295) ← readModuleData "SeedTest.olean"
  let (ext296, _regionExt296) ← readModuleData "Prune.olean"
  let (ext297, _regionExt297) ← readModuleData "Fourier.olean"
  let (ext298, _regionExt298) ← readModuleData "Observe.olean"
  let (ext299, _regionExt299) ← readModuleData "Central.olean"
  let (ext300, _regionExt300) ← readModuleData "Silent.olean"
  let (ext301, _regionExt301) ← readModuleData "DetectFree.olean"
  let (ext302, _regionExt302) ← readModuleData "ActionProof.olean"
  let (ext303, _regionExt303) ← readModuleData "LocalAlgebra.olean"
  let (ext304, _regionExt304) ← readModuleData "MonoRows.olean"
  let (ext305, _regionExt305) ← readModuleData "SparseTest.olean"
  let (ext306, _regionExt306) ← readModuleData "Residual.olean"
  let (ext307, _regionExt307) ← readModuleData "GenericRows.olean"
  let (ext308, _regionExt308) ← readModuleData "Hidden.olean"
  let (ext309, _regionExt309) ← readModuleData "ProjectiveCut.olean"
  let (ext310, _regionExt310) ← readModuleData "ProjectiveSpan.olean"
  let (ext311, _regionExt311) ← readModuleData "ProjectiveRecover.olean"
  let (ext312, _regionExt312) ← readModuleData "CompressedCut.olean"
  let (ext313, _regionExt313) ← readModuleData "BlockTensor.olean"
  let both := data.constants ++ added.constants ++ loc.constants ++ edge.constants ++ ext4.constants ++ ext5.constants ++ ext6.constants ++ ext7.constants ++ ext8.constants ++ ext9.constants ++ ext10.constants ++ ext11.constants ++ ext12.constants ++ ext13.constants ++ ext14.constants ++ ext15.constants ++ ext16.constants ++ ext17.constants ++ ext18.constants ++ ext19.constants ++ ext20.constants ++ ext21.constants ++ ext22.constants ++ ext23.constants ++ ext24.constants ++ ext25.constants ++ ext26.constants ++ ext27.constants ++ ext28.constants ++ ext29.constants ++ ext30.constants ++ ext31.constants ++ ext32.constants ++ ext33.constants ++ ext34.constants ++ ext35.constants ++ ext36.constants ++ ext37.constants ++ ext38.constants ++ ext39.constants ++ ext40.constants ++ ext41.constants ++ ext42.constants ++ ext43.constants ++ ext44.constants ++ ext45.constants ++ ext46.constants ++ ext47.constants ++ ext48.constants ++ ext49.constants ++ ext50.constants ++ ext51.constants ++ ext52.constants ++ ext53.constants ++ ext54.constants ++ ext55.constants ++ ext56.constants ++ ext57.constants ++ ext58.constants ++ ext59.constants ++ ext60.constants ++ ext61.constants ++ ext62.constants ++ ext63.constants ++ ext64.constants ++ ext65.constants ++ ext66.constants ++ ext67.constants ++ ext68.constants ++ ext69.constants ++ ext70.constants ++ ext71.constants ++ ext72.constants ++ ext73.constants ++ ext74.constants ++ ext75.constants ++ ext76.constants ++ ext77.constants ++ ext78.constants ++ ext79.constants ++ ext80.constants ++ ext81.constants ++ ext82.constants ++ ext83.constants ++ ext84.constants ++ ext85.constants ++ ext86.constants ++ ext87.constants ++ ext88.constants ++ ext89.constants ++ ext90.constants ++ ext91.constants ++ ext92.constants ++ ext93.constants ++ ext94.constants ++ ext95.constants ++ ext96.constants ++ ext97.constants ++ ext98.constants ++ ext99.constants ++ ext100.constants ++ ext101.constants ++ ext102.constants ++ ext103.constants ++ ext104.constants ++ ext105.constants ++ ext106.constants ++ ext107.constants ++ ext108.constants ++ ext109.constants ++ ext110.constants ++ ext111.constants ++ ext112.constants ++ ext113.constants ++ ext114.constants ++ ext115.constants ++ ext116.constants ++ ext117.constants ++ ext118.constants ++ ext119.constants ++ ext120.constants ++ ext121.constants ++ ext122.constants ++ ext123.constants ++ ext124.constants ++ ext125.constants ++ ext126.constants ++ ext127.constants ++ ext128.constants ++ ext129.constants ++ ext130.constants ++ ext131.constants ++ ext132.constants ++ ext133.constants ++ ext134.constants ++ ext135.constants ++ ext136.constants ++ ext137.constants ++ ext138.constants ++ ext139.constants ++ ext140.constants ++ ext141.constants ++ ext142.constants ++ ext143.constants ++ ext144.constants ++ ext145.constants ++ ext146.constants ++ ext147.constants ++ ext148.constants ++ ext149.constants ++ ext150.constants ++ ext151.constants ++ ext152.constants ++ ext153.constants ++ ext154.constants ++ ext155.constants ++ ext156.constants ++ ext157.constants ++ ext158.constants ++ ext159.constants ++ ext160.constants ++ ext161.constants ++ ext162.constants ++ ext163.constants ++ ext164.constants ++ ext165.constants ++ ext166.constants ++ ext167.constants ++ ext168.constants ++ ext169.constants ++ ext170.constants ++ ext171.constants ++ ext172.constants ++ ext173.constants ++ ext174.constants ++ ext175.constants ++ ext176.constants ++ ext177.constants ++ ext178.constants ++ ext179.constants ++ ext180.constants ++ ext181.constants ++ ext182.constants ++ ext183.constants ++ ext184.constants ++ ext185.constants ++ ext186.constants ++ ext187.constants ++ ext188.constants ++ ext189.constants ++ ext190.constants ++ ext191.constants ++ ext192.constants ++ ext193.constants ++ ext194.constants ++ ext195.constants ++ ext196.constants ++ ext197.constants ++ ext198.constants ++ ext199.constants ++ ext200.constants ++ ext201.constants ++ ext202.constants ++ ext203.constants ++ ext204.constants ++ ext205.constants ++ ext206.constants ++ ext207.constants ++ ext208.constants ++ ext209.constants ++ ext210.constants ++ ext211.constants ++ ext212.constants ++ ext213.constants ++ ext214.constants ++ ext215.constants ++ ext216.constants ++ ext217.constants ++ ext218.constants ++ ext219.constants ++ ext220.constants ++ ext221.constants ++ ext222.constants ++ ext223.constants ++ ext224.constants ++ ext225.constants ++ ext226.constants ++ ext227.constants ++ ext228.constants ++ ext229.constants ++ ext230.constants ++ ext231.constants ++ ext232.constants ++ ext233.constants ++ ext234.constants ++ ext235.constants ++ ext236.constants ++ ext237.constants ++ ext238.constants ++ ext239.constants ++ ext240.constants ++ ext241.constants ++ ext242.constants ++ ext243.constants ++ ext244.constants ++ ext245.constants ++ ext246.constants ++ ext247.constants ++ ext248.constants ++ ext249.constants ++ ext250.constants ++ ext251.constants ++ ext252.constants ++ ext253.constants ++ ext254.constants ++ ext255.constants ++ ext256.constants ++ ext257.constants ++ ext258.constants ++ ext259.constants ++ ext260.constants ++ ext261.constants ++ ext262.constants ++ ext263.constants ++ ext264.constants ++ ext265.constants ++ ext266.constants ++ ext267.constants ++ ext268.constants ++ ext269.constants ++ ext270.constants ++ ext271.constants ++ ext272.constants ++ ext273.constants ++ ext274.constants ++ ext275.constants ++ ext276.constants ++ ext277.constants ++ ext278.constants ++ ext279.constants ++ ext280.constants ++ ext281.constants ++ ext282.constants ++ ext283.constants ++ ext284.constants ++ ext285.constants ++ ext286.constants ++ ext287.constants ++ ext288.constants ++ ext289.constants ++ ext290.constants ++ ext291.constants ++ ext292.constants ++ ext293.constants ++ ext294.constants ++ ext295.constants ++ ext296.constants ++ ext297.constants ++ ext298.constants ++ ext299.constants ++ ext300.constants ++ ext301.constants ++ ext302.constants ++ ext303.constants ++ ext304.constants ++ ext305.constants ++ ext306.constants ++ ext307.constants ++ ext308.constants ++ ext309.constants ++ ext310.constants ++ ext311.constants ++ ext312.constants ++ ext313.constants
  logInfo m!"modules: {data.constants.size} + {added.constants.size} + {loc.constants.size} + {edge.constants.size} + {ext4.constants.size} + {ext5.constants.size} + {ext6.constants.size} + {ext7.constants.size} + {ext8.constants.size} + {ext9.constants.size} + {ext10.constants.size} + {ext11.constants.size} + {ext12.constants.size} + {ext13.constants.size} + {ext14.constants.size} + {ext15.constants.size} + {ext16.constants.size} + {ext17.constants.size} + {ext18.constants.size} + {ext19.constants.size} + {ext20.constants.size} + {ext21.constants.size} + {ext22.constants.size} + {ext23.constants.size} + {ext24.constants.size} + {ext25.constants.size} + {ext26.constants.size} + {ext27.constants.size} + {ext28.constants.size} + {ext29.constants.size} + {ext30.constants.size} + {ext31.constants.size} + {ext32.constants.size} + {ext33.constants.size} + {ext34.constants.size} + {ext35.constants.size} + {ext36.constants.size} + {ext37.constants.size} + {ext38.constants.size} + {ext39.constants.size} + {ext40.constants.size} + {ext41.constants.size} + {ext42.constants.size} + {ext43.constants.size} + {ext44.constants.size} + {ext45.constants.size} + {ext46.constants.size} + {ext47.constants.size} + {ext48.constants.size} + {ext49.constants.size} + {ext50.constants.size} + {ext51.constants.size} + {ext52.constants.size} + {ext53.constants.size} + {ext54.constants.size} + {ext55.constants.size} + {ext56.constants.size} + {ext57.constants.size} + {ext58.constants.size} + {ext59.constants.size} + {ext60.constants.size} + {ext61.constants.size} + {ext62.constants.size} + {ext63.constants.size} + {ext64.constants.size} + {ext65.constants.size} + {ext66.constants.size} + {ext67.constants.size} + {ext68.constants.size} + {ext69.constants.size} + {ext70.constants.size} + {ext71.constants.size} + {ext72.constants.size} + {ext73.constants.size} + {ext74.constants.size} + {ext75.constants.size} + {ext76.constants.size} + {ext77.constants.size} + {ext78.constants.size} + {ext79.constants.size} + {ext80.constants.size} + {ext81.constants.size} + {ext82.constants.size} + {ext83.constants.size} + {ext84.constants.size} + {ext85.constants.size} + {ext86.constants.size} + {ext87.constants.size} + {ext88.constants.size} + {ext89.constants.size} + {ext90.constants.size} + {ext91.constants.size} + {ext92.constants.size} + {ext93.constants.size} + {ext94.constants.size} + {ext95.constants.size} + {ext96.constants.size} + {ext97.constants.size} + {ext98.constants.size} + {ext99.constants.size} + {ext100.constants.size} + {ext101.constants.size} + {ext102.constants.size} + {ext103.constants.size} + {ext104.constants.size} + {ext105.constants.size} + {ext106.constants.size} + {ext107.constants.size} + {ext108.constants.size} + {ext109.constants.size} + {ext110.constants.size} + {ext111.constants.size} + {ext112.constants.size} + {ext113.constants.size} + {ext114.constants.size} + {ext115.constants.size} + {ext116.constants.size} + {ext117.constants.size} + {ext118.constants.size} + {ext119.constants.size} + {ext120.constants.size} + {ext121.constants.size} + {ext122.constants.size} + {ext123.constants.size} + {ext124.constants.size} + {ext125.constants.size} + {ext126.constants.size} + {ext127.constants.size} + {ext128.constants.size} + {ext129.constants.size} + {ext130.constants.size} + {ext131.constants.size} + {ext132.constants.size} + {ext133.constants.size} + {ext134.constants.size} + {ext135.constants.size} + {ext136.constants.size} + {ext137.constants.size} + {ext138.constants.size} + {ext139.constants.size} + {ext140.constants.size} + {ext141.constants.size} + {ext142.constants.size} + {ext143.constants.size} + {ext144.constants.size} + {ext145.constants.size} + {ext146.constants.size} + {ext147.constants.size} + {ext148.constants.size} + {ext149.constants.size} + {ext150.constants.size} + {ext151.constants.size} + {ext152.constants.size} + {ext153.constants.size} + {ext154.constants.size} + {ext155.constants.size} + {ext156.constants.size} + {ext157.constants.size} + {ext158.constants.size} + {ext159.constants.size} + {ext160.constants.size} + {ext161.constants.size} + {ext162.constants.size} + {ext163.constants.size} + {ext164.constants.size} + {ext165.constants.size} + {ext166.constants.size} + {ext167.constants.size} + {ext168.constants.size} + {ext169.constants.size} + {ext170.constants.size} + {ext171.constants.size} + {ext172.constants.size} + {ext173.constants.size} + {ext174.constants.size} + {ext175.constants.size} + {ext176.constants.size} + {ext177.constants.size} + {ext178.constants.size} + {ext179.constants.size} + {ext180.constants.size} + {ext181.constants.size} + {ext182.constants.size} + {ext183.constants.size} + {ext184.constants.size} + {ext185.constants.size} + {ext186.constants.size} + {ext187.constants.size} + {ext188.constants.size} + {ext189.constants.size} + {ext190.constants.size} + {ext191.constants.size} + {ext192.constants.size} + {ext193.constants.size} + {ext194.constants.size} + {ext195.constants.size} + {ext196.constants.size} + {ext197.constants.size} + {ext198.constants.size} + {ext199.constants.size} + {ext200.constants.size} + {ext201.constants.size} + {ext202.constants.size} + {ext203.constants.size} + {ext204.constants.size} + {ext205.constants.size} + {ext206.constants.size} + {ext207.constants.size} + {ext208.constants.size} + {ext209.constants.size} + {ext210.constants.size} + {ext211.constants.size} + {ext212.constants.size} + {ext213.constants.size} + {ext214.constants.size} + {ext215.constants.size} + {ext216.constants.size} + {ext217.constants.size} + {ext218.constants.size} + {ext219.constants.size} + {ext220.constants.size} + {ext221.constants.size} + {ext222.constants.size} + {ext223.constants.size} + {ext224.constants.size} + {ext225.constants.size} + {ext226.constants.size} + {ext227.constants.size} + {ext228.constants.size} + {ext229.constants.size} + {ext230.constants.size} + {ext231.constants.size} + {ext232.constants.size} + {ext233.constants.size} + {ext234.constants.size} + {ext235.constants.size} + {ext236.constants.size} + {ext237.constants.size} + {ext238.constants.size} + {ext239.constants.size} + {ext240.constants.size} + {ext241.constants.size} + {ext242.constants.size} + {ext243.constants.size} + {ext244.constants.size} + {ext245.constants.size} + {ext246.constants.size} + {ext247.constants.size} + {ext248.constants.size} + {ext249.constants.size} + {ext250.constants.size} + {ext251.constants.size} + {ext252.constants.size} + {ext253.constants.size} + {ext254.constants.size} + {ext255.constants.size} + {ext256.constants.size} + {ext257.constants.size} + {ext258.constants.size} + {ext259.constants.size} + {ext260.constants.size} + {ext261.constants.size} + {ext262.constants.size} + {ext263.constants.size} + {ext264.constants.size} + {ext265.constants.size} + {ext266.constants.size} + {ext267.constants.size} + {ext268.constants.size} + {ext269.constants.size} + {ext270.constants.size} + {ext271.constants.size} + {ext272.constants.size} + {ext273.constants.size} + {ext274.constants.size} + {ext275.constants.size} + {ext276.constants.size} + {ext277.constants.size} + {ext278.constants.size} + {ext279.constants.size} + {ext280.constants.size} + {ext281.constants.size} + {ext282.constants.size} + {ext283.constants.size} + {ext284.constants.size} + {ext285.constants.size} + {ext286.constants.size} + {ext287.constants.size} + {ext288.constants.size} + {ext289.constants.size} + {ext290.constants.size} + {ext291.constants.size} + {ext292.constants.size} + {ext293.constants.size} + {ext294.constants.size} + {ext295.constants.size} + {ext296.constants.size} + {ext297.constants.size} + {ext298.constants.size} + {ext299.constants.size} + {ext300.constants.size} + {ext301.constants.size} + {ext302.constants.size} + {ext303.constants.size} + {ext304.constants.size} + {ext305.constants.size} + {ext306.constants.size} + {ext307.constants.size} + {ext308.constants.size} + {ext309.constants.size} + {ext310.constants.size} + {ext311.constants.size} + {ext312.constants.size} + {ext313.constants.size} constants"
  let mut db : Std.HashMap Name ConstantInfo := {}
  let mut skipped : Array String := #[]
  let mut nThm : Nat := 0
  for ci in both do
    if ci.isUnsafe || ci.isPartial then
      if ci.isTheorem then throwError "excluded theorem {ci.name}"
      skipped := skipped.push ((if ci.isUnsafe then "U|" else "P|") ++ ci.name.toString)
      continue
    match ci with
    | .axiomInfo _ | .quotInfo _ => throwError "unexpected primitive {ci.name}"
    | _ => pure ()
    if ci.isTheorem then nThm := nThm+1
    if (base.find? ci.name).isSome then throwError "pre-existing constant {ci.name}"
    if db.contains ci.name then throwError "duplicate constant {ci.name}"
    if ci.type.hasSorry || ((ci.value? (allowOpaque := true)).any Expr.hasSorry) then
      throwError "proof placeholder in {ci.name}"
    db := db.insert ci.name ci
  logInfo m!"base modules: {base.header.modules.size}"
  logInfo m!"module: {both.size} constants, {nThm} theorems, {skipped.size} skipped"
  if skipped.size > 0 then logInfo (String.intercalate "\n" skipped.toList)
  let checked ← base.replay db
  unless checked.header.trustLevel == 0 do throwError "changed trust level"
  let mut verified : Array String := #[]
  for (k,ci) in db.toList do
    let some c := checked.find? k | throwError "missing {k}"
    unless c.levelParams == ci.levelParams do throwError "different parameters {k}"
    unless c.type == ci.type do throwError "different type {k}"
    unless c.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do throwError "different body {k}"
    if c.isTheorem then
      unless (c.value? (allowOpaque := true)).isSome do throwError "missing proof {k}"
      verified := verified.push ("T|" ++ k.toString)
    else
      verified := verified.push ("D|" ++ k.toString)
  logInfo (String.intercalate "\n" verified.toList)
  let mut edges : Array String := #[]
  for (k,ci) in db.toList do
    let mut refs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      refs := refs ++ v.getUsedConstants
    match ci with
    | .inductInfo i => refs := refs ++ i.all.toArray ++ i.ctors.toArray
    | .ctorInfo i => refs := refs.push i.induct
    | .recInfo i =>
      refs := refs ++ i.all.toArray
      for rule in i.rules do
        refs := (refs.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
    for dep in refs do
      unless (base.find? dep).isSome do
        edges := edges.push ("E|" ++ k.toString ++ "\t" ++ dep.toString)
  logInfo (String.intercalate "\n" edges.toList)
  logInfo m!"kernel replay OK: {verified.size} verified"
