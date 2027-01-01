import Green9.FromPartition

/-!
# Oscillation from a common partition and a mean error

An energy estimate on the ambient group gives a mean error bound on
the parent. The cover construction allows any family of tests sharing
one exact progression partition.
-/

namespace Green9
noncomputable section
open scoped BigOperators
open Finset

theorem parent_mean_of_energy {p : ℕ} [NeZero p] (P : Finset ℕ) (f : ZMod p → ℂ)
    (d : ℝ) (hd : 0 ≤ d)
    (he : (𝔼 x, ‖f x‖^2) ≤ d^2 * (𝔼 x, indicator p P x)) :
    (𝔼 x, indicator p P x * ‖f x‖) ≤ d * (𝔼 x, indicator p P x) := by
  have hp : 0 ≤ 𝔼 x, indicator p P x := by
    apply expect_nonneg
    intro x _
    unfold indicator
    split <;> norm_num
  have hsq (x : ZMod p) : (indicator p P x)^2 = indicator p P x := by
    unfold indicator
    split <;> norm_num
  have hc := expect_mul_sq_le_sq_mul_sq univ (indicator p P) (fun x => ‖f x‖)
  simp only [hsq] at hc
  apply le_of_sq_le_sq _ (mul_nonneg hd hp)
  exact hc.trans ((mul_le_mul_of_nonneg_left he hp).trans_eq (by ring))

variable {N p n : ℕ} [NeZero p] {δ D : ℝ} {ι : Type} {ts : ι → ZMod p → ℝ} {P : Finset ℕ}

theorem cover_of_partition_error (a q l : Fin n → ℕ) (b : ι → Fin n → ℝ)
    (r : ι → ZMod p → ℝ) (hP : P ⊆ Finset.Icc 1 N)
    (hq : ∀ i, 0 < q i) (hl : ∀ i, 1 ≤ l i)
    (hsub : ∀ i, progression (a i) (q i) (l i) ⊆ P)
    (hD : ∀ i, Real.log (2 * (N : ℝ)) / Real.log (2 * (l i : ℝ)) ≤ D)
    (hc : ∀ x ∈ P, ∃! i, x ∈ progression (a i) (q i) (l i))
    (herr : ∀ j i (x : ZMod p), x.val ∈ progression (a i) (q i) (l i) →
      |ts j x - b j i| ≤ r j x)
    (hmean : ∀ j, (𝔼 x, indicator p P x * r j x) ≤ δ * (𝔼 x, indicator p P x)) :
    ∃ (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : ι → Fin n → ℝ),
      (∀ k, GoodCell N p D (v k)) ∧ (∀ x, ∑ k, v k x = indicator p P x) ∧
      ∀ i, oscillation v (b i) (ts i) 1 ≤ δ * (𝔼 x, indicator p P x) := by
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

end
end Green9
