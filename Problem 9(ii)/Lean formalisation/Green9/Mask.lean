import Green9.GraphTerms

/-!
# Restricting graph averages to pieces of their support

A disjoint cover with a small remainder allows one to sum the masked
terms. The uniform error is at most the proportion of omitted pairs.
-/

namespace Green9
open Finset
open scoped BigOperators
noncomputable section

def active {p : ℕ} [NeZero p] (c : ZMod p → ZMod p → ℂ) : Finset (ZMod p × ZMod p) :=
  univ.filter (fun z => c z.1 z.2 ≠ 0)

def mask {p : ℕ} (c : ZMod p → ZMod p → ℂ) (V : Finset (ZMod p × ZMod p))
    (h k : ZMod p) : ℂ :=
  if (h,k) ∈ V then c h k else 0

variable {p : ℕ} [NeZero p]

private def graphPoint (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (x h k : ZMod p) : ℝ :=
  (f (x+h) * (f (x+k) * f (x+k+h))) * (c h k * ZMod.stdAddChar (x * r h k)).re

private lemma graphPoint_mask (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (V : Finset (ZMod p × ZMod p)) (x h k : ZMod p) :
    graphPoint f r (mask c V) x h k =
      (if (h,k) ∈ V then (1 : ℝ) else 0) * graphPoint f r c x h k := by
  by_cases hz : (h,k) ∈ V <;> simp [graphPoint, mask, hz]

private lemma graphPoint_bound (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (x h k : ZMod p) : |graphPoint f r c x h k| ≤ 1 := by
  have hre : |(c h k * ZMod.stdAddChar (x * r h k)).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_char, mul_one]
    exact hc h k
  unfold graphPoint
  simp only [abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (hf _) (by positivity)
    (mul_le_one₀ (hf _) (abs_nonneg _) (hf _))) (abs_nonneg _) hre

private lemma pair_density (R : Finset (ZMod p × ZMod p)) :
    (𝔼 h, 𝔼 k, if (h,k) ∈ R then (1 : ℝ) else 0) = (R.card : ℝ) / (p : ℝ)^2 := by
  have hsum : (∑ h, ∑ k, if (h,k) ∈ R then (1 : ℝ) else 0) = R.card := by
    rw [← Fintype.sum_prod_type' (fun h k => if (h,k) ∈ R then (1 : ℝ) else 0)]
    simp
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_div, hsum, div_div, sq]

/-- Masking a graph average by the pieces of its partition changes the
result by at most the density of the remaining pairs. -/
theorem masked_error {p M : ℕ} [NeZero p] {δ : ℝ} (f : ZMod p → ℝ)
    (r : ZMod p → ZMod p → ZMod p) (c : ZMod p → ZMod p → ℂ)
    (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (V : Fin M → Finset (ZMod p × ZMod p)) (R : Finset (ZMod p × ZMod p))
    (hr : (R.card : ℝ) ≤ δ * (p : ℝ)^2)
    (he : ∀ z, (if z ∈ active c then (1 : ℝ) else 0) =
      (if z ∈ R then (1 : ℝ) else 0) + ∑ i, if z ∈ V i then (1 : ℝ) else 0)
    (x : ZMod p) :
    |graphAverage f r c x - ∑ i, graphAverage f r (mask c (V i)) x| ≤ δ := by
  have hpoint (h k : ZMod p) :
      |graphPoint f r c x h k - ∑ i, graphPoint f r (mask c (V i)) x h k| ≤
        if (h,k) ∈ R then (1 : ℝ) else 0 := by
    have hact : (if (h,k) ∈ active c then (1 : ℝ) else 0) * graphPoint f r c x h k =
        graphPoint f r c x h k := by
      by_cases ha : c h k = 0
      · simp [graphPoint, ha]
      · simp [active, ha]
    rw [he, add_mul, sum_mul] at hact
    simp only [graphPoint_mask]
    rw [show graphPoint f r c x h k -
        ∑ i, (if (h,k) ∈ V i then (1 : ℝ) else 0) * graphPoint f r c x h k =
        (if (h,k) ∈ R then (1 : ℝ) else 0) * graphPoint f r c x h k by
      exact sub_eq_of_eq_add hact.symm]
    split
    · rw [one_mul]
      exact graphPoint_bound f r c hf hc x h k
    · rw [zero_mul, abs_zero]
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  apply le_trans _ ((div_le_iff₀ (sq_pos_of_pos hp)).mpr hr)
  rw [← pair_density]
  change |(𝔼 h, 𝔼 k, graphPoint f r c x h k) -
    ∑ i, 𝔼 h, 𝔼 k, graphPoint f r (mask c (V i)) x h k| ≤ _
  simp only [← expect_sum_comm, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect ?_)
  intro h _
  exact (abs_expect_le _ _).trans (expect_le_expect (fun k _ => hpoint h k))

end
end Green9
