import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.RootsOfUnity.Complex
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
  let both := data.constants ++ added.constants ++ loc.constants ++ edge.constants ++ ext4.constants ++ ext5.constants ++ ext6.constants ++ ext7.constants ++ ext8.constants ++ ext9.constants ++ ext10.constants ++ ext11.constants ++ ext12.constants ++ ext13.constants ++ ext14.constants ++ ext15.constants ++ ext16.constants ++ ext17.constants ++ ext18.constants ++ ext19.constants
  logInfo m!"modules: {data.constants.size} + {added.constants.size} + {loc.constants.size} + {edge.constants.size} + {ext4.constants.size} + {ext5.constants.size} + {ext6.constants.size} + {ext7.constants.size} + {ext8.constants.size} + {ext9.constants.size} + {ext10.constants.size} + {ext11.constants.size} + {ext12.constants.size} + {ext13.constants.size} + {ext14.constants.size} + {ext15.constants.size} + {ext16.constants.size} + {ext17.constants.size} + {ext18.constants.size} + {ext19.constants.size} constants"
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
