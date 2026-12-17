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
  let libs := data.imports ++ ((more.imports ++ loc.imports ++ edge.imports).filter fun i => i.module != `WeightedGrowth)
  let base := (← importModules libs {} (trustLevel := 0)).toKernelEnv
  let both := data.constants ++ more.constants ++ loc.constants ++ edge.constants
  logInfo m!"modules: {data.constants.size} + {more.constants.size} + {loc.constants.size} + {edge.constants.size} constants"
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
