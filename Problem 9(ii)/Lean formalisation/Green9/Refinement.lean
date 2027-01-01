import Green9.Regularity

/-!
# Weighted oscillation under refinement

Refining a cell permits a new approximating constant on each of its
children. A local bound for the mean of the weight controls the cost of
returning to the constant chosen on the parent cell.
-/

namespace Green9
noncomputable section
open scoped BigOperators Classical
open Finset
variable {p : ℕ} [NeZero p] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Total weighted absolute error of cellwise constant approximations. -/
def oscillation (a : ι → ZMod p → ℝ) (b : ι → ℝ) (t w : ZMod p → ℝ) : ℝ :=
  ∑ i, 𝔼 x, a i x * w x * |t x - b i|

private theorem oscillation_reindex [DecidableEq ι] (a : ι → ZMod p → ℝ) (b : ι → ℝ)
    (a' : κ → ZMod p → ℝ) (t w : ZMod p → ℝ) (π : κ → ι)
    (hπ : ∀ i x, a i x = ∑ j, if π j = i then a' j x else 0) :
    oscillation a b t w = oscillation a' (b ∘ π) t w := by
  unfold oscillation
  simp_rw [hπ, sum_mul, expect_sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp [ite_mul]

private theorem cell_step (a t w : ZMod p → ℝ) (b c B : ℝ)
    (ha : ∀ x, 0 ≤ a x) (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B)
    (hmean : (𝔼 x, a x * w x) ≤ B * (𝔼 x, a x)) :
    (𝔼 x, a x * w x * |t x - b|) ≤
      (𝔼 x, a x * w x * |t x - c|) +
        B * ((𝔼 x, a x * |t x - b|) + (𝔼 x, a x * |t x - c|)) := by
  calc
    _ ≤ (𝔼 x, a x * w x * |t x - c|) + (𝔼 x, a x * w x) * |c - b| := by
      rw [expect_mul, ← expect_add_distrib]
      apply expect_le_expect
      intro x _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le (t x) c b) (mul_nonneg (ha x) (hw x))
    _ ≤ (𝔼 x, a x * w x * |t x - c|) + (B * (𝔼 x, a x)) * |c - b| :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hmean (abs_nonneg _))
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      rw [expect_mul, ← expect_add_distrib]
      apply expect_le_expect
      intro x _
      rw [← mul_add, abs_sub_comm c b, abs_sub_comm (t x) b]
      exact mul_le_mul_of_nonneg_left (abs_sub_le b (t x) c) (ha x)

/-- A single change of resolution. Only the means on the finer cells
need a uniform upper bound. -/
theorem oscillation_step [DecidableEq ι] (a : ι → ZMod p → ℝ) (b : ι → ℝ)
    (a' : κ → ZMod p → ℝ) (b' : κ → ℝ) (t w : ZMod p → ℝ)
    (π : κ → ι) (B : ℝ)
    (ha : ∀ i x, 0 ≤ a' i x) (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B)
    (hmean : ∀ i, (𝔼 x, a' i x * w x) ≤ B * (𝔼 x, a' i x))
    (hπ : ∀ i x, a i x = ∑ j, if π j = i then a' j x else 0) :
    oscillation a b t w ≤ oscillation a' b' t w +
      B * (oscillation a b t 1 + oscillation a' b' t 1) := by
  rw [oscillation_reindex a b a' t w π hπ, oscillation_reindex a b a' t 1 π hπ]
  unfold oscillation
  simp only [Pi.one_apply, mul_one]
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun j _ => cell_step (a' j) t w (b (π j)) (b' j) B
    (ha j) hw hB (hmean j))

/-- The pointwise upper bound for the weight gives the terminal estimate. -/
theorem oscillation_bound (a : ι → ZMod p → ℝ) (b : ι → ℝ) (t w : ZMod p → ℝ)
    (B : ℝ) (ha : ∀ i x, 0 ≤ a i x) (hw : ∀ x, w x ≤ B) :
    oscillation a b t w ≤ B * oscillation a b t 1 := by
  unfold oscillation
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  simp only [Pi.one_apply, mul_one, ← mul_assoc, mul_comm B (a i x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x) (ha i x))
    (abs_nonneg _)

end
end Green9
