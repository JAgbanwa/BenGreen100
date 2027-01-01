import Green9.ParentEnergy

/-!
# Stability of oscillation on an exact cover

An error measured on the parent is charged only once, regardless of
how many cells meet each point.
-/

namespace Green9
open Finset
open scoped BigOperators

variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

theorem oscillation_mean_error
    (v : ι → ZMod p → ℝ) (b : ι → ℝ) (P : Finset ℕ) (T U : ZMod p → ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (hm : ∀ x, ∑ i, v i x = indicator p P x) :
    oscillation v b T 1 ≤ (𝔼 x, indicator p P x * |T x - U x|) + oscillation v b U 1 := by
  unfold oscillation
  simp only [Pi.one_apply, mul_one, ← expect_sum_comm, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [← hm x, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le (T x) (U x) (b i)) (hv i x)

theorem oscillation_error
    (v : ι → ZMod p → ℝ) (b : ι → ℝ) (P : Finset ℕ) (T U : ZMod p → ℝ)
    (δ ε : ℝ) (hv : ∀ i x, 0 ≤ v i x) (hm : ∀ x, ∑ i, v i x = indicator p P x)
    (ht : ∀ x : ZMod p, x.val ∈ P → |T x - U x| ≤ δ)
    (hu : oscillation v b U 1 ≤ ε * (𝔼 x, indicator p P x)) :
    oscillation v b T 1 ≤ (δ + ε) * (𝔼 x, indicator p P x) := by
  rw [add_mul]
  refine (oscillation_mean_error v b P T U hv hm).trans (add_le_add ?_ hu)
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  by_cases hx : x.val ∈ P
  · simpa only [indicator, if_pos hx, one_mul, mul_one] using ht x hx
  · simp [indicator, hx]

end Green9
