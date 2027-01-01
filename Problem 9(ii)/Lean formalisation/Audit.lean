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

#check Green9.problem9ii_iff_r5
#check Green9.r5_bound_of_local
#check Green9.r5_bound_of_dualRegularity
#print axioms Green9.r5_bound_of_local
#print axioms Green9.failure_forces_bad_tests
#print axioms Green9.subdivideFrequencies
#print axioms Green9.signed_sum_templates
#check Green9.r5_bound_of_graphRegularity
#print axioms Green9.order_two_split
#print axioms Green9.dual4_decomposition
#print axioms Green9.bounded_graph_decomposition
#print axioms Green9.r5_bound_of_graphRegularity
#print axioms Green9.failure_forces_bad_graphs
#print axioms Green9.extend_rows
#print axioms Green9.complete_matrix
#print axioms Green9.graph_completion
#print axioms Green9.quad_offsets
#print axioms Green9.square_hits
#print axioms Green9.cube_hits
#print axioms Green9.simultaneous_boxes
#print axioms Green9.mixed_flattening
#check Green9.graph_boxes
#print axioms Green9.graph_boxes
#print axioms Green9.line_flattening
#print axioms Green9.graph_frequencies
#print axioms Green9.sample_boxes
#print axioms Green9.freeze_box
#print axioms Green9.graph_subboxes
#print axioms Green9.frozen_local_form
#print axioms Green9.line_series
#print axioms Green9.series_cover
#print axioms Green9.line_cover
#print axioms Green9.local_lines
#print axioms Green9.APFit.glue
#print axioms Green9.APFit.perturb
#print axioms Green9.APFit.map
#print axioms Green9.APFit.cells
#print axioms Green9.series_fit
#print axioms Green9.lines_fit
#print axioms Green9.local_fit
#print axioms Green9.mixture_fit
#print axioms Green9.graph_fit_interval
#print axioms Green9.GraphTest.affine
#check Green9.graph_fit
#print axioms Green9.graph_fit
#print axioms Green9.graph_cover
#check Green9.graph_oscillation
#print axioms Green9.graph_oscillation
#print axioms Green9.cover_length
#print axioms Green9.three_scales
