import Lean.Replay
import Lean.Util.Path

/-!
Run after building the project. Read the project modules as data, then
replay their declarations into an environment that imports only external
dependencies. Lean checks the declarations again, without running any
project proof tactics. Audit.lean separately checks axiom dependencies.
-/
open Lean

/-- Use the statement body from a module compiled with Mathlib alone.
The kernel must accept the proof constant at this separately elaborated type. -/
def checkStatement (env : Environment) (data : ModuleData) (claim proof : Name) : IO Unit := do
  let some (.defnInfo spec) := data.constants.find? (fun ci => ci.name == claim)
    | throw <| IO.userError s!"Missing statement {claim}"
  let decl := Declaration.thmDecl {
    name := `Comparison ++ claim, levelParams := [], type := spec.value, value := mkConst proof }
  match env.addDeclCore 0 decl (cancelTk? := none) with
  | .error e => throw <| IO.userError (← e.toMessageData {} |>.toString)
  | .ok _ => IO.println s!"Kernel checked {proof} against {claim} from Statements.lean."

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.headD "Green9").toName
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut theorems := 0
  let mut skipped := 0
  let mut copies := 0
  repeat
    match todo with
    | [] => break
    | m :: ms =>
      todo := ms
      if seen.contains m then continue
      seen := seen.insert m
      if !(`Green9).isPrefixOf m then
        imports := imports.push { module := m }
        continue
      let (data, _) ← readModuleData (← findOLean m)
      modules := modules + 1
      for imp in data.imports do
        todo := imp.module :: todo
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          unless ci.isUnsafe do throw <| IO.userError s!"Project axiom {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped + 1
          continue
        if let .thmInfo _ := ci then theorems := theorems + 1
        if let some prev := decls[ci.name]? then
          match prev, ci with
          | .thmInfo a, .thmInfo b =>
            unless a == b do throw <| IO.userError s!"Conflicting theorem {ci.name}"
            copies := copies + 1
          | _, _ => throw <| IO.userError s!"Repeated declaration {ci.name}"
        decls := decls.insert ci.name ci
  if theorems == 0 then throw <| IO.userError "No theorems to replay"
  let base ← importModules imports {} 0
  if base.header.moduleNames.any (fun m => (`Green9).isPrefixOf m) then
    throw <| IO.userError "The dependency environment contains project modules"
  let env ← Environment.replay decls base
  for (name, _) in decls do
    unless env.contains name do
      throw <| IO.userError s!"Missing replayed declaration {name}"
  if root == `Green9 then
    for name in [`Green9.graphRegularity, `Green9.problem9ii, `Green9.r5_bound,
        `Green9.five_term_bound] do
      let some (.thmInfo _) := env.find? name
        | throw <| IO.userError s!"Missing theorem {name}"
    let (data, _) ← readModuleData (← findOLean `Statements)
    for imp in data.imports do
      unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
        throw <| IO.userError s!"Unexpected statement import {imp.module}"
    checkStatement env data `PowerReturnClaim `Green9.power_return_explicit
    checkStatement env data `FiveTermClaim `Green9.five_term_bound
  IO.println s!"Kernel replay passed for {theorems - copies} distinct theorems in {modules} modules."
  IO.println s!"Found {copies} identical copies of theorem declarations."
  IO.println s!"Replayed {decls.size} declarations. Skipped {skipped} unsafe or partial declarations."
