import Green9
import Lean.Util.CollectAxioms

/-!
Check the dependency closure of every theorem in the imported
Green9 modules, including private declarations. An unexpected axiom
is a hard error. The final type checks display the hypotheses separately.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Green9).isPrefixOf mod then
      for c in data.constants do
        if let .thmInfo _ := c then names := names.push c.name
      modules := modules + 1
  if names.isEmpty then throwError "No project declarations found"
  let walk : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, seen) := (walk.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in seen.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"Checked {names.size} theorem declarations in {modules} modules. Axioms used: {seen.axioms}"

#check Green9.power_return
#check Green9.hitBound_eq
#check Green9.power_return_explicit
#print axioms Green9.power_return_explicit
#check Green9.Cost.target
#check Green9.graph_threshold
#check Green9.common_progression_cover
#check Green9.graphRegularity
#print axioms Green9.graphRegularity
#check Green9.localRegularity
#check Green9.unweightedRegularity
#check Green9.dualRegularity
#check Green9.problem9ii_iff_r5
#check Green9.problem9ii
#print axioms Green9.problem9ii
#check Green9.r5_bound
#print axioms Green9.r5_bound
#check Green9.five_term_bound
#print axioms Green9.five_term_bound

/- State the interval, progression, quantifiers and target without project definitions. -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a d : ℕ, (∀ i : ℕ, i < 5 → a + i*d ∈ A) → d = 0) →
      (A.card : ℝ) ≤ C * N / (Real.log N) ^ c :=
  Green9.five_term_bound
