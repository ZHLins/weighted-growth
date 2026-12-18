import Lean.Elab.Command
import Lean.Replay
import Lean4Lean.Replay
open Lean in
set_option maxRecDepth 16384 in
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
  let libs := data.imports ++ ((more.imports ++ loc.imports ++ edge.imports ++ ext4.imports ++ ext5.imports ++ ext6.imports ++ ext7.imports ++ ext8.imports ++ ext9.imports ++ ext10.imports ++ ext11.imports ++ ext12.imports ++ ext13.imports ++ ext14.imports ++ ext15.imports ++ ext16.imports ++ ext17.imports ++ ext18.imports ++ ext19.imports ++ ext20.imports ++ ext21.imports ++ ext22.imports ++ ext23.imports ++ ext24.imports ++ ext25.imports ++ ext26.imports ++ ext27.imports ++ ext28.imports ++ ext29.imports ++ ext30.imports ++ ext31.imports ++ ext32.imports ++ ext33.imports ++ ext34.imports ++ ext35.imports ++ ext36.imports ++ ext37.imports ++ ext38.imports ++ ext39.imports ++ ext40.imports ++ ext41.imports ++ ext42.imports ++ ext43.imports ++ ext44.imports ++ ext45.imports ++ ext46.imports ++ ext47.imports ++ ext48.imports ++ ext49.imports ++ ext50.imports ++ ext51.imports ++ ext52.imports ++ ext53.imports ++ ext54.imports ++ ext55.imports ++ ext56.imports ++ ext57.imports ++ ext58.imports ++ ext59.imports ++ ext60.imports ++ ext61.imports ++ ext62.imports ++ ext63.imports ++ ext64.imports ++ ext65.imports ++ ext66.imports ++ ext67.imports ++ ext68.imports ++ ext69.imports ++ ext70.imports ++ ext71.imports ++ ext72.imports ++ ext73.imports ++ ext74.imports ++ ext75.imports ++ ext76.imports ++ ext77.imports ++ ext78.imports ++ ext79.imports ++ ext80.imports).filter fun i => i.module != `WeightedGrowth && i.module != `Further && i.module != `LocalEquivalence && i.module != `FieldBoundary && i.module != `ConstantBounds && i.module != `InfiniteConstants && i.module != `LocalCriterion && i.module != `RestrictScalars && i.module != `TorsionObstruction && i.module != `FieldCriterion && i.module != `AffineReal && i.module != `AffineSeparation && i.module != `FiniteBalls && i.module != `RealBoundary && i.module != `RealTwo && i.module != `FreeReal && i.module != `Threshold && i.module != `EqualityQueries && i.module != `PrimeWindow && i.module != `PrimeExample && i.module != `RunPolynomial && i.module != `BlockLaw && i.module != `CyclotomicCount && i.module != `FieldBlock && i.module != `RunPolynomialLength && i.module != `RunPolynomialCertificates && i.module != `CyclotomicExact && i.module != `RecoverValue && i.module != `AllOrders && i.module != `ShiftLaw && i.module != `RunPolynomialTail && i.module != `RationalLength && i.module != `PrimeProducts && i.module != `JordanMoves && i.module != `JordanRead && i.module != `MultipleRoots && i.module != `JordanSlow && i.module != `FullLength && i.module != `Budget && i.module != `TowerMoves && i.module != `TowerSlow && i.module != `TowerRead && i.module != `OrderSum && i.module != `OrderCertificates && i.module != `DepthCompare && i.module != `TowerBound && i.module != `TransferLaw && i.module != `CharZeroLength && i.module != `CubicGain && i.module != `DepthSize && i.module != `BoxPairs && i.module != `Collision && i.module != `PairMoment && i.module != `DyadicSum && i.module != `HeavyPairs && i.module != `NearQuartic && i.module != `ShortPower && i.module != `ExpUpper && i.module != `ShortC && i.module != `PathTest && i.module != `LocalGrowth && i.module != `AllDimensions && i.module != `GoodWords && i.module != `SquareFree && i.module != `WordAction && i.module != `LocalAction && i.module != `InfiniteBound && i.module != `BinaryCore && i.module != `BinaryAction && i.module != `BinaryBound && i.module != `FCSubgroup && i.module != `Cheap && i.module != `FCRate && i.module != `FCLarge && i.module != `LampGroup && i.module != `LampFinite && i.module != `LampCount && i.module != `LampRate && i.module != `FiniteSpace && i.module != `EverySpace && i.module != `Characterization)
  let base := (← importModules libs {} (trustLevel := 0)).toKernelEnv
  let both := data.constants ++ more.constants ++ loc.constants ++ edge.constants ++ ext4.constants ++ ext5.constants ++ ext6.constants ++ ext7.constants ++ ext8.constants ++ ext9.constants ++ ext10.constants ++ ext11.constants ++ ext12.constants ++ ext13.constants ++ ext14.constants ++ ext15.constants ++ ext16.constants ++ ext17.constants ++ ext18.constants ++ ext19.constants ++ ext20.constants ++ ext21.constants ++ ext22.constants ++ ext23.constants ++ ext24.constants ++ ext25.constants ++ ext26.constants ++ ext27.constants ++ ext28.constants ++ ext29.constants ++ ext30.constants ++ ext31.constants ++ ext32.constants ++ ext33.constants ++ ext34.constants ++ ext35.constants ++ ext36.constants ++ ext37.constants ++ ext38.constants ++ ext39.constants ++ ext40.constants ++ ext41.constants ++ ext42.constants ++ ext43.constants ++ ext44.constants ++ ext45.constants ++ ext46.constants ++ ext47.constants ++ ext48.constants ++ ext49.constants ++ ext50.constants ++ ext51.constants ++ ext52.constants ++ ext53.constants ++ ext54.constants ++ ext55.constants ++ ext56.constants ++ ext57.constants ++ ext58.constants ++ ext59.constants ++ ext60.constants ++ ext61.constants ++ ext62.constants ++ ext63.constants ++ ext64.constants ++ ext65.constants ++ ext66.constants ++ ext67.constants ++ ext68.constants ++ ext69.constants ++ ext70.constants ++ ext71.constants ++ ext72.constants ++ ext73.constants ++ ext74.constants ++ ext75.constants ++ ext76.constants ++ ext77.constants ++ ext78.constants ++ ext79.constants ++ ext80.constants
  logInfo m!"modules: {data.constants.size} + {more.constants.size} + {loc.constants.size} + {edge.constants.size} + {ext4.constants.size} + {ext5.constants.size} + {ext6.constants.size} + {ext7.constants.size} + {ext8.constants.size} + {ext9.constants.size} + {ext10.constants.size} + {ext11.constants.size} + {ext12.constants.size} + {ext13.constants.size} + {ext14.constants.size} + {ext15.constants.size} + {ext16.constants.size} + {ext17.constants.size} + {ext18.constants.size} + {ext19.constants.size} + {ext20.constants.size} + {ext21.constants.size} + {ext22.constants.size} + {ext23.constants.size} + {ext24.constants.size} + {ext25.constants.size} + {ext26.constants.size} + {ext27.constants.size} + {ext28.constants.size} + {ext29.constants.size} + {ext30.constants.size} + {ext31.constants.size} + {ext32.constants.size} + {ext33.constants.size} + {ext34.constants.size} + {ext35.constants.size} + {ext36.constants.size} + {ext37.constants.size} + {ext38.constants.size} + {ext39.constants.size} + {ext40.constants.size} + {ext41.constants.size} + {ext42.constants.size} + {ext43.constants.size} + {ext44.constants.size} + {ext45.constants.size} + {ext46.constants.size} + {ext47.constants.size} + {ext48.constants.size} + {ext49.constants.size} + {ext50.constants.size} + {ext51.constants.size} + {ext52.constants.size} + {ext53.constants.size} + {ext54.constants.size} + {ext55.constants.size} + {ext56.constants.size} + {ext57.constants.size} + {ext58.constants.size} + {ext59.constants.size} + {ext60.constants.size} + {ext61.constants.size} + {ext62.constants.size} + {ext63.constants.size} + {ext64.constants.size} + {ext65.constants.size} + {ext66.constants.size} + {ext67.constants.size} + {ext68.constants.size} + {ext69.constants.size} + {ext70.constants.size} + {ext71.constants.size} + {ext72.constants.size} + {ext73.constants.size} + {ext74.constants.size} + {ext75.constants.size} + {ext76.constants.size} + {ext77.constants.size} + {ext78.constants.size} + {ext79.constants.size} + {ext80.constants.size} constants"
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
