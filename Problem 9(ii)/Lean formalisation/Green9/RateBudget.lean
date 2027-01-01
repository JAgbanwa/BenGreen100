import Green9.RateGraphDefs

/-! # Verification of the explicit graph approximation parameters -/
namespace Green9

private theorem rate_budget_part (a d : ℝ) (hd : 0 < d) {k : ℕ}
    (hk : 0 < k) (hle : ⌈a/d⌉₊ ≤ k) : a/(k:ℝ) ≤ d := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hle))

theorem rate_ap_budget (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    let J := graphJ ε
    let A := graphA n ε
    let K := graphK n ε
    let δ := graphDelta ε
    1 ≤ J ∧ 128*(2*J)^2 ≤ A ∧ 3*884 < A ∧ 0 < K ∧ 0 < δ ∧
      (((n * graphTerms ε:ℕ):ℝ) * (5/(K:ℝ)) ≤ δ^2) ∧
      5*(((n * graphTerms ε:ℕ):ℝ)*(894/(A:ℝ))) ≤ δ ∧
      1/(J:ℝ) + (graphTerms ε:ℝ) * (δ + (3*δ + δ)) ≤ ε := by
  intro J A K δ
  have hJ : 0 < J := Nat.succ_pos _
  have hj : 1/(J:ℝ) ≤ ε/2 := rate_budget_part _ _ (by positivity) hJ (Nat.le_succ _)
  have hc : 0 < graphTerms ε := by
    change 0 < 16*(2*J)^2
    positivity
  have hd : 0 < δ := by unfold δ graphDelta; positivity
  have hK : 0 < K := Nat.succ_pos _
  have hA : 0 < A := Nat.succ_pos _
  refine ⟨hJ,?_,?_,hK,hd,?_,?_,?_⟩
  · unfold J A graphA
    omega
  · unfold A graphA
    omega
  · rw [← mul_div_assoc]
    exact rate_budget_part _ _ (by positivity) hK (Nat.le_succ _)
  · rw [← mul_div_assoc,← mul_div_assoc]
    apply rate_budget_part _ _ hd hA
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  · have heq : δ * (10*(graphTerms ε:ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [heq,hj]

end Green9
