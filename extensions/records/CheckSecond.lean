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
  let libs := data.imports ++ ((more.imports ++ loc.imports ++ edge.imports ++ ext4.imports ++ ext5.imports ++ ext6.imports ++ ext7.imports ++ ext8.imports ++ ext9.imports ++ ext10.imports ++ ext11.imports ++ ext12.imports ++ ext13.imports ++ ext14.imports ++ ext15.imports ++ ext16.imports ++ ext17.imports ++ ext18.imports ++ ext19.imports).filter fun i => i.module != `WeightedGrowth && i.module != `Further && i.module != `LocalEquivalence && i.module != `FieldBoundary && i.module != `ConstantBounds && i.module != `InfiniteConstants && i.module != `LocalCriterion && i.module != `RestrictScalars && i.module != `TorsionObstruction && i.module != `FieldCriterion && i.module != `AffineReal && i.module != `AffineSeparation && i.module != `FiniteBalls && i.module != `RealBoundary && i.module != `RealTwo && i.module != `FreeReal && i.module != `Threshold && i.module != `EqualityQueries && i.module != `PrimeWindow && i.module != `PrimeExample)
  let base := (← importModules libs {} (trustLevel := 0)).toKernelEnv
  let both := data.constants ++ more.constants ++ loc.constants ++ edge.constants ++ ext4.constants ++ ext5.constants ++ ext6.constants ++ ext7.constants ++ ext8.constants ++ ext9.constants ++ ext10.constants ++ ext11.constants ++ ext12.constants ++ ext13.constants ++ ext14.constants ++ ext15.constants ++ ext16.constants ++ ext17.constants ++ ext18.constants ++ ext19.constants
  logInfo m!"modules: {data.constants.size} + {more.constants.size} + {loc.constants.size} + {edge.constants.size} + {ext4.constants.size} + {ext5.constants.size} + {ext6.constants.size} + {ext7.constants.size} + {ext8.constants.size} + {ext9.constants.size} + {ext10.constants.size} + {ext11.constants.size} + {ext12.constants.size} + {ext13.constants.size} + {ext14.constants.size} + {ext15.constants.size} + {ext16.constants.size} + {ext17.constants.size} + {ext18.constants.size} + {ext19.constants.size} constants"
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
