import Green9.LineSeries

/-!
# Weighted sums of single-shift expressions

A common step permits every summand to use the same cyclic Fourier basis.
The total absolute weight controls both the resulting coefficient mass
and the approximation error, including for the empty family.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem line_combination {p M : ℕ} [NeZero p] [NeZero (4*M)] {κ : Type} [Fintype κ]
    (G d : κ → ZMod p → ℂ) (r : κ → ZMod p → ZMod p) (a : κ → ℂ) (W : ℝ)
    (hw : ∑ j, ‖a j‖ ≤ W) (hg : ∀ j x, ‖G j x‖ ≤ 1) (hd : ∀ j x, ‖d j x‖ ≤ 1)
    (q x : ZMod p) (hM : 0 < M) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ j b (u : ℕ), u < M → phaseErr (q * (r j (b+q*u)-r j b)) ≤ δ) :
    ∃ c : ZMod (4*M) → ℂ, (∑ r, ‖c r‖) ≤ 4*W ∧
      ∀ t : ℕ, t < 2*M →
        ‖(∑ j, a j * lineMean (G j) (d j) (r j) (x+q*t)) - series c t‖ ≤ 2*M*W*δ := by
  choose c hc he using fun j =>
    line_series (G j) (d j) (r j) (hg j) (hd j) q x M hM δ (hf j)
  let C (u : ZMod (4*M)) := ∑ j, a j * c j u
  refine ⟨C,?_,?_⟩
  · calc
      _ ≤ ∑ u, ∑ j, ‖a j * c j u‖ := sum_le_sum fun u _ => norm_sum_le _ _
      _ = ∑ j, ‖a j‖ * ∑ u, ‖c j u‖ := by
        rw [sum_comm]
        simp only [norm_mul, mul_sum]
      _ ≤ ∑ j, ‖a j‖ * 4 := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hw (by norm_num)
  · intro t ht
    have hc' : series C t = ∑ j, a j * series (c j) t := by
      simp only [series, C, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rw [hc', ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j, ‖a j‖ * ((t:ℝ)*δ) := by
        refine sum_le_sum fun j _ => ?_
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (he j t ht) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, ← mul_assoc, mul_comm (∑ j, ‖a j‖)]
        have ht' : (t:ℝ) ≤ 2*M := by exact_mod_cast ht.le
        gcongr

end Green9
