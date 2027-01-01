import Green9.CorrelationSeries

/-!
# Truncating a correlation on the spectrum of the first factor

The size of the retained set uses only the bound on the first input.
The mean-square error uses only the bound on the second input.
-/
namespace Green9
open Finset
open scoped BigOperators
variable {p : ℕ} [NeZero p]

theorem slice_mass (f : ZMod p → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ r, ‖cCoeff f r‖^2 ≤ 1 := by
  rw [cCoeff_parseval]
  exact expect_le univ_nonempty (fun x _ => pow_le_one₀ (norm_nonneg _) (hf x))

theorem slice_coeff_bound (f : ZMod p → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (r : ZMod p) :
    ‖cCoeff f r‖ ≤ 1 := by
  have he := (single_le_sum (f := fun u => ‖cCoeff f u‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ r)).trans (slice_mass f hf)
  nlinarith only [he]

theorem slice_spectrum_card (f : ZMod p → ℂ) (η : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η) :
    ((univ.filter fun r => η ≤ ‖cCoeff f r‖).card : ℝ) ≤ 1 / η^2 := by
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (fun r hr => pow_le_pow_left₀ hη.le (mem_filter.mp hr).2 2)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans (slice_mass f hf)

theorem truncate_slice (f g : ZMod p → ℂ) (η : ℝ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    (𝔼 x, ‖(𝔼 y, f (x+y)*g y) - series (fun r =>
      if η ≤ ‖cCoeff f r‖ then cCoeff f r * cCoeff g (-r) else 0) x‖^2) ≤ η^2 := by
  let c (r : ZMod p) := cCoeff f r * cCoeff g (-r)
  let d (r : ZMod p) := if η ≤ ‖cCoeff f r‖ then c r else 0
  have hex (x) : (𝔼 y, f (x+y)*g y) - series d x = series (fun r => c r - d r) x := by
    rw [correlation_expansion]
    simp only [series, c, sub_mul, sum_sub_distrib]
  change (𝔼 x, ‖(𝔼 y, f (x+y)*g y) - series d x‖^2) ≤ η^2
  simp only [hex, series_parseval]
  have hneg : ∑ r, ‖cCoeff g (-r)‖^2 ≤ 1 :=
    (Fintype.sum_equiv (Equiv.neg _) _ (fun r => ‖cCoeff g r‖^2)
      (fun r => by rw [Equiv.neg_apply])).le.trans (slice_mass g hg)
  calc
    _ ≤ ∑ r, η^2 * ‖cCoeff g (-r)‖^2 := by
      refine sum_le_sum fun r _ => ?_
      unfold d
      split
      · rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        positivity
      · rename_i h
        rw [sub_zero, show c r = _ from rfl, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (lt_of_not_ge h).le 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) hneg

end Green9
