import Lean.Elab.Command
import Lean.Replay
import Lean4Lean.Replay
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let (data, _region) ← readModuleData "WeightedGrowth.olean"
  let (more, _region2) ← readModuleData "Further.olean"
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
  let libs := data.imports ++ ((more.imports ++ loc.imports ++ edge.imports ++ ext4.imports ++ ext5.imports ++ ext6.imports ++ ext7.imports ++ ext8.imports ++ ext9.imports ++ ext10.imports ++ ext11.imports ++ ext12.imports ++ ext13.imports ++ ext14.imports ++ ext15.imports ++ ext16.imports ++ ext17.imports ++ ext18.imports ++ ext19.imports ++ ext20.imports ++ ext21.imports ++ ext22.imports ++ ext23.imports ++ ext24.imports ++ ext25.imports ++ ext26.imports ++ ext27.imports ++ ext28.imports ++ ext29.imports ++ ext30.imports ++ ext31.imports ++ ext32.imports ++ ext33.imports ++ ext34.imports ++ ext35.imports ++ ext36.imports ++ ext37.imports).filter fun i => i.module != `WeightedGrowth && i.module != `Further && i.module != `LocalEquivalence && i.module != `FieldBoundary && i.module != `ConstantBounds && i.module != `InfiniteConstants && i.module != `LocalCriterion && i.module != `RestrictScalars && i.module != `TorsionObstruction && i.module != `FieldCriterion && i.module != `AffineReal && i.module != `AffineSeparation && i.module != `FiniteBalls && i.module != `RealBoundary && i.module != `RealTwo && i.module != `FreeReal && i.module != `Threshold && i.module != `EqualityQueries && i.module != `PrimeWindow && i.module != `PrimeExample && i.module != `RunPolynomial && i.module != `BlockLaw && i.module != `CyclotomicCount && i.module != `FieldBlock && i.module != `RunPolynomialLength && i.module != `RunPolynomialCertificates && i.module != `CyclotomicExact && i.module != `RecoverValue && i.module != `AllOrders && i.module != `ShiftLaw && i.module != `RunPolynomialTail && i.module != `RationalLength && i.module != `PrimeProducts && i.module != `JordanMoves && i.module != `JordanRead && i.module != `MultipleRoots && i.module != `JordanSlow && i.module != `FullLength)
  let base := (← importModules libs {} (trustLevel := 0)).toKernelEnv
  let both := data.constants ++ more.constants ++ loc.constants ++ edge.constants ++ ext4.constants ++ ext5.constants ++ ext6.constants ++ ext7.constants ++ ext8.constants ++ ext9.constants ++ ext10.constants ++ ext11.constants ++ ext12.constants ++ ext13.constants ++ ext14.constants ++ ext15.constants ++ ext16.constants ++ ext17.constants ++ ext18.constants ++ ext19.constants ++ ext20.constants ++ ext21.constants ++ ext22.constants ++ ext23.constants ++ ext24.constants ++ ext25.constants ++ ext26.constants ++ ext27.constants ++ ext28.constants ++ ext29.constants ++ ext30.constants ++ ext31.constants ++ ext32.constants ++ ext33.constants ++ ext34.constants ++ ext35.constants ++ ext36.constants ++ ext37.constants
  logInfo m!"modules: {data.constants.size} + {more.constants.size} + {loc.constants.size} + {edge.constants.size} + {ext4.constants.size} + {ext5.constants.size} + {ext6.constants.size} + {ext7.constants.size} + {ext8.constants.size} + {ext9.constants.size} + {ext10.constants.size} + {ext11.constants.size} + {ext12.constants.size} + {ext13.constants.size} + {ext14.constants.size} + {ext15.constants.size} + {ext16.constants.size} + {ext17.constants.size} + {ext18.constants.size} + {ext19.constants.size} + {ext20.constants.size} + {ext21.constants.size} + {ext22.constants.size} + {ext23.constants.size} + {ext24.constants.size} + {ext25.constants.size} + {ext26.constants.size} + {ext27.constants.size} + {ext28.constants.size} + {ext29.constants.size} + {ext30.constants.size} + {ext31.constants.size} + {ext32.constants.size} + {ext33.constants.size} + {ext34.constants.size} + {ext35.constants.size} + {ext36.constants.size} + {ext37.constants.size} constants"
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
    let (_,env) ← Lean4Lean.Replay.replay {newConstants := db} base
    return (env.find? key).isSome
  unless ← checkProbe (mkConst ``True.intro) do throwError "calibration theorem was not accepted"
  let rejected ← try
    let _ ← checkProbe (mkConst ``Nat.zero)
    pure false
  catch _ =>
    pure true
  unless rejected do throwError "ill-typed theorem accepted"
  logInfo m!"control: accepted True.intro, rejected Nat.zero at target True, trust {trust}"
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
  let (_,checked) ← Lean4Lean.Replay.replay {newConstants := db} base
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
  logInfo m!"kernel replay OK: {verified.size} verified"
