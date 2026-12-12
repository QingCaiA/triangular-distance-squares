import Lean
open Lean

abbrev Cache := Std.HashMap Name (Array Name)

partial def depsOf (env : Environment) (n : Name) : StateT Cache IO (Array Name) := do
  if let some known := (← get)[n]? then return known
  let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
  modify (·.insert n #[])
  let mut inputs := ci.type.getUsedConstants
  let mut result : Array Name := #[]
  match ci with
  | .axiomInfo _ => result := #[n]
  | .defnInfo d => inputs := inputs ++ d.value.getUsedConstants
  | .thmInfo d => inputs := inputs ++ d.value.getUsedConstants
  | .opaqueInfo d => inputs := inputs ++ d.value.getUsedConstants
  | .inductInfo d => inputs := inputs ++ d.ctors.toArray
  | _ => pure ()
  for k in inputs do
    for a in ← depsOf env k do
      unless result.contains a do result := result.push a
  modify (·.insert n result)
  return result

/-- Independently traverse the dependencies of every declaration owned by these
modules. Do not consult per-module precomputed axiom summaries. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Tri }] {} 0
  let allowed : Array Name := #[`propext, `Quot.sound, `Classical.choice]
  let mut names : Array Name := #[]
  let mut modules := 0
  let mut thms := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Tri).isPrefixOf m then
      IO.println s!"{m}  {md.constants.size} declarations"
      modules := modules + 1
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Unsafe or partial declaration {ci.name}"
        if ci matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {ci.name}"
        unless env.contains ci.name do throw <| IO.userError s!"Absent declaration {ci.name}"
        if ci matches .thmInfo _ then thms := thms + 1
        names := names.push ci.name
  if modules != 11 || thms == 0 then throw <| IO.userError "Incomplete import"
  let (table, _) ← (names.mapM fun n => do return (n, ← depsOf env n)).run {}
  for (n, deps) in table do
    for d in deps do
      unless allowed.contains d do throw <| IO.userError s!"Disallowed axiom {d} in {n}"
    IO.println s!"{n}  {deps.toList}"
  IO.println s!"PASS  {modules} modules, {names.size} declarations, {thms} theorem declarations including generated ones"
