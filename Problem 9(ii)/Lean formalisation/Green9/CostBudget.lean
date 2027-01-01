import Green9.CostSteps
import Green9.RateGraphDefs

/-! # The polynomial part of the graph budget -/
namespace Green9.Cost

variable {n : ScaleInput → ℕ} {ε : ScaleInput → ℝ}

theorem graph_j (he : PolyCost fun x => (ε x)⁻¹) :
    PolyCost fun x => (graphJ (ε x) : ℝ) := by
  unfold graphJ
  cost_clean
  cost_arith

theorem graph_terms (he : PolyCost fun x => (ε x)⁻¹) :
    PolyCost fun x => (graphTerms (ε x) : ℝ) := by
  have hj := graph_j he
  unfold graphTerms
  cost_clean
  cost_arith

theorem graph_delta (he : PolyCost fun x => (ε x)⁻¹) :
    PolyCost fun x => (graphDelta (ε x))⁻¹ := by
  have ht := graph_terms he
  unfold graphDelta
  cost_clean
  cost_arith

theorem graph_delta_pos {e : ℝ} (he : 0 < e) : 0 < graphDelta e := by
  unfold graphDelta graphTerms graphJ
  positivity

theorem small_delta (he : ∀ x, 0 < ε x) (hu : ∀ x, ε x ≤ 1) :
    PolyCost fun x => graphDelta (ε x) := by
  apply (Cost.const (b := false) zero_le_one).mono
  intro x
  refine ⟨(graph_delta_pos (he x)).le,?_⟩
  have ht : 1 ≤ graphTerms (ε x) := by
    unfold graphTerms graphJ
    exact Nat.succ_le_of_lt (by positivity)
  have ht' : (1:ℝ) ≤ graphTerms (ε x) := by exact_mod_cast ht
  exact div_le_one_of_le₀ (by linarith [hu x]) (by positivity)

theorem graph_k (hn : PolyCost fun x => (n x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    PolyCost fun x => (graphK (n x) (ε x):ℝ) := by
  have ht := graph_terms he
  have hd := graph_delta he
  unfold graphK
  cost_clean
  cost_arith

theorem graph_a (hn : PolyCost fun x => (n x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    PolyCost fun x => (graphA (n x) (ε x):ℝ) := by
  have hj := graph_j he
  have ht := graph_terms he
  have hd := graph_delta he
  unfold graphA
  cost_clean
  cost_arith

theorem target_list : PolyCost fun x => (⌈x.S^2000⌉₊:ℝ) := (input.pow _).ceil

theorem target_accuracy : PolyCost fun x => (1/x.S^2000)⁻¹ := by
  simp only [one_div,inv_inv]
  exact input.pow _

end Green9.Cost
