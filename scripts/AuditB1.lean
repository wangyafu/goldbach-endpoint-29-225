import GoldbachB1
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name, info) in env.constants do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[index.toNat]!
    unless Name.isPrefixOf `GoldbachT12.B1 moduleName ||
      Name.isPrefixOf `GoldbachB1 moduleName do continue
    if let .axiomInfo _ := info then
      throwError "Custom axiom in {moduleName}: {name}"
    let axioms ← withEnv env (collectAxioms name)
    let unexpected := axioms.filter (fun n ↦ !allowed.contains n)
    if !unexpected.isEmpty then
      throwError "Unexpected axioms in {moduleName}: {name} uses {unexpected}"
    modules := modules.insert moduleName (modules.getD moduleName 0+1)
    checked := checked + 1
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"Declarations audited: {checked}; modules containing declarations: {modules.size}"
