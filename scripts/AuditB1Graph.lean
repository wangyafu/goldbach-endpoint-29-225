import GoldbachB1
import Lean.Util.FoldConsts

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := []
  let mut modules : Std.HashSet Name := {}
  for (name, info) in env.constants do
    let some index := env.getModuleIdxFor? name | continue
    let source := env.allImportedModuleNames[index.toNat]!
    unless (`GoldbachT12.B1).isPrefixOf source || (`GoldbachB1).isPrefixOf source do continue
    if let .axiomInfo _ := info then
      throwError "Custom axiom in {source}: {name}"
    pending := name :: pending
    modules := modules.insert source
  let declarations := pending.length
  if declarations == 0 then throwError "No declarations audited"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing proof dependency {name}"
    if let .axiomInfo _ := info then
      unless allowed.contains name do throwError "Unexpected axiom: {name}"
      axioms := axioms.insert name
    pending := info.getUsedConstantsAsSet.toList ++ pending
  logInfo m!"Declarations audited: {declarations}; modules containing declarations: {modules.size}"
  logInfo m!"Transitive declarations visited: {seen.size}; axioms: {axioms.toArray.qsort Name.lt}"
