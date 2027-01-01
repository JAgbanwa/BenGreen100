import Green9.Local

/-!
# Ordinary progression partitions as averaging cells

A disjoint partition of the parent set gives an exact decomposition of
its indicator on the cyclic group. The approximation error may vary from
point to point, provided its mean on the parent is small.
-/

namespace Green9
noncomputable section
open scoped BigOperators
open Finset

variable {N p m n : ℕ} [NeZero p] {S D : ℝ} {ts : Fin m → ZMod p → ℝ} {P : Finset ℕ}

/-- An averaged error bound on the parent suffices. No comparison between
the size of the modulus and the endpoints of the parent is required. -/
theorem split_of_partition_error (a q l : Fin n → ℕ) (b : Fin m → Fin n → ℝ)
    (r : Fin m → ZMod p → ℝ) (hP : P ⊆ Finset.Icc 1 N)
    (hq : ∀ i, 0 < q i) (hl : ∀ i, 1 ≤ l i)
    (hsub : ∀ i, progression (a i) (q i) (l i) ⊆ P)
    (hD : ∀ i, Real.log (2 * (N : ℝ)) / Real.log (2 * (l i : ℝ)) ≤ D)
    (hc : ∀ x ∈ P, ∃! i, x ∈ progression (a i) (q i) (l i))
    (herr : ∀ j i (x : ZMod p), x.val ∈ progression (a i) (q i) (l i) →
      |ts j x - b j i| ≤ r j x)
    (hmean : ∀ j, (𝔼 x, indicator p P x * r j x) ≤ fineTol S * (𝔼 x, indicator p P x)) :
    Split N D S ts (indicator p P) := by
  let v (i : Fin n) := indicator p (progression (a i) (q i) (l i))
  have hgood (i : Fin n) : GoodCell N p D (v i) := by
    left
    refine ⟨a i, q i, l i, hq i, hl i, (hsub i).trans hP, hD i, 1, zero_le_one, ?_⟩
    funext x
    exact (one_mul _).symm
  have hmass (x : ZMod p) : ∑ i, v i x = indicator p P x := by
    by_cases hx : x.val ∈ P
    · obtain ⟨i, hi, huniq⟩ := hc x.val hx
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp only [v, indicator, if_pos hi, if_pos hx]
      · intro k _ hki
        exact if_neg (fun hk => hki (huniq k hk))
    · rw [show indicator p P x = 0 from if_neg hx]
      apply sum_eq_zero
      intro i _
      exact if_neg (fun hi => hx (hsub i hi))
  refine ⟨n, v, b, hgood, hmass, ?_⟩
  intro j
  refine le_trans ?_ (hmean j)
  unfold oscillation
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  rw [← hmass x, sum_mul]
  apply sum_le_sum
  intro i _
  rw [Pi.one_apply, mul_one]
  by_cases hx : x.val ∈ progression (a i) (q i) (l i)
  · exact mul_le_mul_of_nonneg_left (herr j i x hx) ((hgood i).nonneg x)
  · rw [show v i x = 0 from if_neg hx, zero_mul, zero_mul]

/-- Pointwise approximation on each progression is the constant-error case. -/
theorem split_of_partition (a q l : Fin n → ℕ) (b : Fin m → Fin n → ℝ)
    (hP : P ⊆ Finset.Icc 1 N) (hq : ∀ i, 0 < q i) (hl : ∀ i, 1 ≤ l i)
    (hsub : ∀ i, progression (a i) (q i) (l i) ⊆ P)
    (hD : ∀ i, Real.log (2 * (N : ℝ)) / Real.log (2 * (l i : ℝ)) ≤ D)
    (hc : ∀ x ∈ P, ∃! i, x ∈ progression (a i) (q i) (l i))
    (herr : ∀ j i (x : ZMod p), x.val ∈ progression (a i) (q i) (l i) →
      |ts j x - b j i| ≤ fineTol S) :
    Split N D S ts (indicator p P) := by
  refine split_of_partition_error a q l b (fun _ _ => fineTol S)
    hP hq hl hsub hD hc herr ?_
  intro j
  rw [← expect_mul, mul_comm]

end
end Green9
