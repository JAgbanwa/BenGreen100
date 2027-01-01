import Green9.GraphTerms

namespace Green9
noncomputable section
open scoped BigOperators
open Finset
variable {p : ℕ} [NeZero p]

def boxPoint (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (x h k : ZMod p) : ℝ :=
  (f (x+h) * (f (x+k) * f (x+k+h))) * (c h k * ZMod.stdAddChar (x * r h k)).re

def boxMean (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D : ℕ)
    (z : ZMod p × ZMod p) (x : ZMod p) : ℝ :=
  𝔼 w : Fin D × Fin D, boxPoint f r c x (z.1+q*↑w.1.val) (z.2+q*↑w.2.val)

theorem box_point_bound (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (x h k : ZMod p) : |boxPoint f r c x h k| ≤ 1 := by
  have hre : |(c h k * ZMod.stdAddChar (x * r h k)).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_char, mul_one]
    exact hc h k
  simp only [boxPoint, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (hf _) (by positivity)
    (mul_le_one₀ (hf _) (abs_nonneg _) (hf _))) (abs_nonneg _) hre

theorem box_mean_bound (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D : ℕ)
    (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (z : ZMod p × ZMod p) (x : ZMod p) : |boxMean f r c q D z x| ≤ 1 := by
  cases D with
  | zero => simp [boxMean, Fintype.expect_eq_sum_div_card]
  | succ D =>
    unfold boxMean
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    exact fun _ _ => box_point_bound f r c hf hc x _ _

/-- Each shift within the box translates the uniform law of its origin.
Thus averaging over the origins recovers the original graph average. -/
theorem box_mean_identity (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D : ℕ) (hD : 0 < D) (x : ZMod p) :
    (𝔼 z, boxMean f r c q D z x) = graphAverage f r c x := by
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  unfold boxMean
  rw [expect_comm]
  apply Eq.trans _ (Fintype.expect_const (ι := Fin D × Fin D) (graphAverage f r c x))
  apply expect_congr rfl
  intro w _
  calc
    _ = 𝔼 z : ZMod p × ZMod p, boxPoint f r c x z.1 z.2 :=
      Fintype.expect_equiv (Equiv.addRight (q*↑w.1.val, q*↑w.2.val)) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ, expect_product]; rfl

end
end Green9
