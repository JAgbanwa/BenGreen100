import Green9.DualSpectrum

/-!
# Uniform Fourier truncation in every order at least two

The last two directions are evaluated by their Fourier series. Averaging
the remaining factors, which are one-bounded, does not increase the error.
-/

namespace Green9
noncomputable section
open scoped BigOperators
open Finset
variable {p : ℕ} [NeZero p] {η : ℝ} {f : ZMod p → ℝ}

def diff (f : ZMod p → ℝ) (h : ZMod p) (x : ZMod p) : ℝ := f x * f (x+h)

omit [NeZero p] in
theorem diff_bound (hf : ∀ x, |f x| ≤ 1) (h x : ZMod p) : |diff f h x| ≤ 1 := by
  rw [diff, abs_mul]
  exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)

def truncated (η : ℝ) : ℕ → (ZMod p → ℝ) → ZMod p → ℝ
  | 0, f => fun x => (partial2 f η x).re
  | n+1, f => fun x => 𝔼 h, f (x+h) * truncated η n (diff f h) x

theorem dual_tail (hη : 0 < η) (n : ℕ) (hf : ∀ x, |f x| ≤ 1) (x : ZMod p) :
    |dual p (n+2) f x - truncated η n f x| ≤ η := by
  induction n generalizing f with
  | zero =>
    simpa only [zero_add, truncated, Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans (dual2_tail hf hη x)
  | succ n ih =>
    rw [show n.succ + 2 = (n+2)+1 by omega, dual, truncated, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro h _
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (ih (diff_bound hf h))

/-- The order-four formula explicitly displays the two shifts and the
large coefficients of the second multiplicative derivative. -/
theorem dual4_tail (hη : 0 < η) (hf : ∀ x, |f x| ≤ 1) (x : ZMod p) :
    |dual p 4 f x -
      𝔼 h, 𝔼 k, (f (x+h) * (f (x+k) * f (x+k+h))) *
        (partial2 (diff (diff f h) k) η x).re| ≤ η := by
  have hh := dual_tail hη 2 hf x
  simp only [truncated, mul_expect, ← mul_assoc] at hh
  exact hh

theorem partial2_variation (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (x y : ZMod p) (h : ∀ r ∈ spectrum f η,
      ‖ZMod.stdAddChar (x*r) - ZMod.stdAddChar (y*r)‖ ≤ η) :
    ‖partial2 f η x - partial2 f η y‖ ≤ η := by
  rw [partial2, partial2, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ spectrum f η, ‖amplitude f r‖ * η := by
      refine sum_le_sum fun r hr => ?_
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (h r hr) (norm_nonneg _)
    _ ≤ η := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hη.le
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans
          (amplitude_mass hf))

theorem dual2_variation (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (x y : ZMod p) (h : ∀ r ∈ spectrum f η,
      ‖ZMod.stdAddChar (x*r) - ZMod.stdAddChar (y*r)‖ ≤ η) :
    |dual p 2 f x - dual p 2 f y| ≤ 3 * η := by
  have hb : |truncated η 0 f x - truncated η 0 f y| ≤ η := by
    simpa only [truncated, Complex.sub_re] using
      (Complex.abs_re_le_norm _).trans (partial2_variation hf hη x y h)
  have hx := abs_le.mp (dual_tail hη 0 hf x)
  have hy := abs_le.mp (dual_tail hη 0 hf y)
  norm_num at hx hy
  exact abs_le.mpr ⟨by linarith [abs_le.mp hb], by linarith [abs_le.mp hb]⟩

end
end Green9
