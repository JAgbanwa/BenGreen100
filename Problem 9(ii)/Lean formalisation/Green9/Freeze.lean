import Green9.BoxAverages
import Green9.DefectIteration

namespace Green9
noncomputable section
variable {p : ℕ} [NeZero p]

/-- Keep the phase at the origin x and replace its slope along the progression. -/
def frozenPoint (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (x d θ : ZMod p) (t : ℕ) (h k : ZMod p) : ℝ :=
  (f (x+d*(t:ZMod p)+h) * (f (x+d*(t:ZMod p)+k) * f (x+d*(t:ZMod p)+k+h))) *
    (c h k * ZMod.stdAddChar (x*r h k+d*(t:ZMod p)*θ)).re

theorem freeze_point (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (x d θ : ZMod p) (t : ℕ) (h k : ZMod p) (ε : ℝ)
    (he : phaseErr (d*(r h k-θ)) ≤ ε) :
    |boxPoint f r c (x+d*(t:ZMod p)) h k - frozenPoint f r c x d θ t h k| ≤ (t:ℝ)*ε := by
  have hf' : |f (x+d*(t:ZMod p)+h) * (f (x+d*(t:ZMod p)+k) * f (x+d*(t:ZMod p)+k+h))| ≤ 1 := by
    simp only [abs_mul]
    exact mul_le_one₀ (hf _) (by positivity) (mul_le_one₀ (hf _) (abs_nonneg _) (hf _))
  have hs : (x+d*(t:ZMod p))*r h k - (x*r h k+d*(t:ZMod p)*θ) = ↑t * (d*(r h k-θ)) := by ring
  unfold boxPoint frozenPoint
  rw [← mul_sub, abs_mul, ← Complex.sub_re, ← mul_sub]
  refine (mul_le_of_le_one_left (abs_nonneg _) hf').trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, ← phaseErr_sub_eq, hs]
  have hnonneg : 0 ≤ phaseErr ((t : ZMod p) * (d*(r h k-θ))) := norm_nonneg _
  exact (mul_le_of_le_one_left hnonneg (hc h k)).trans
    ((phaseErr_nat_mul t _).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

/-- Move the phase depending on the index t into the first translated input.
The compensation in the coefficient depends on the offset v alone. -/
theorem frozen_point_absorb (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (x d θ : ZMod p) (t : ℕ) (h k : ZMod p) (v : ℕ) :
    frozenPoint f r c x d θ t h k =
      ((((f (x+d*(t:ZMod p)+h) : ℂ) * ZMod.stdAddChar (d*((t+v:ℕ):ZMod p)*θ)) *
        ((f (x+d*(t:ZMod p)+k) : ℂ) * (f (x+d*(t:ZMod p)+k+h) : ℂ))) *
        (c h k * ZMod.stdAddChar (x*r h k) * ZMod.stdAddChar (-(d*(v:ZMod p)*θ)))).re := by
  have hs : ZMod.stdAddChar (x*r h k+d*(t:ZMod p)*θ) =
      ZMod.stdAddChar (x*r h k) * ZMod.stdAddChar (d*((t+v:ℕ):ZMod p)*θ) *
        ZMod.stdAddChar (-(d*(v:ZMod p)*θ)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  unfold frozenPoint
  have hreal (a : ℝ) (b : ℂ) : a * b.re = ((a : ℂ) * b).re := by simp [Complex.mul_re]
  rw [hs, hreal]
  simp only [Complex.ofReal_mul]
  congr 1
  ring

end
end Green9
