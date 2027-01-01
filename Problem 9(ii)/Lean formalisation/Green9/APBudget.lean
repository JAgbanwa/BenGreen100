import Green9.GraphSubboxes

/-!
# Error budget for a finite family of graph tests

Choose the number of terms first, then the per-term accuracy. The box
cutoff and sample count can then absorb the two remaining error bounds.
-/

namespace Green9

private theorem ap_budget_part (a d : ℝ) (hd : 0 < d) (m : ℕ) :
    ∃ k : ℕ, m < k ∧ a/(k:ℝ) ≤ d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (m:ℝ) (a/d))
  obtain ⟨hm,ha⟩ := max_lt_iff.mp hk
  have hk₀ : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hm
  refine ⟨k,by exact_mod_cast hm,(div_le_iff₀ hk₀).mpr ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hd).mp ha).le

theorem ap_budget (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (J L K : ℕ) (δ : ℝ), 1 ≤ J ∧ 128*(2*J)^2 ≤ L ∧ 3*884 < L ∧
      0 < K ∧ 0 < δ ∧
      ((n * (16*(2*J)^2) : ℕ) : ℝ) * (5/(K:ℝ)) ≤ δ^2 ∧
      5*(((n * (16*(2*J)^2) : ℕ) : ℝ)*(894/(L:ℝ))) ≤ δ ∧
      1/(J:ℝ) + (((16*(2*J)^2 : ℕ) : ℝ) * (δ + (3*δ + δ))) ≤ ε := by
  obtain ⟨J,hJ,hj⟩ := ap_budget_part 1 (ε/2) (by positivity) 0
  let c : ℝ := ((16*(2*J)^2 : ℕ) : ℝ)
  let a : ℝ := ((n * (16*(2*J)^2) : ℕ) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let δ := ε / (10*c)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hk⟩ := ap_budget_part (a*5) (δ^2) (by positivity) 0
  obtain ⟨L,hL,hl⟩ := ap_budget_part (5*(a*894)) δ hd (max (128*(2*J)^2) (3*884))
  obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hL
  refine ⟨J,L,K,δ,hJ,hl₁.le,hl₂,hK,hd,?_,?_,?_⟩
  · rw [← mul_div_assoc]
    exact hk
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact hl
  · have heq : δ * (10*c) = ε := div_mul_cancel₀ _ (by positivity)
    change 1/(J:ℝ) + c * (δ + (3*δ + δ)) ≤ ε
    linarith

end Green9
