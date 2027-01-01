import Green9.BoxLinear

namespace Green9
open Finset

/-- Dilating both shifts and the phase multiplier gives the cubic coefficient.
Outside the old exceptional set, its error adds to the amplified cluster radius. -/
theorem box_dilation {p : ℕ} [NeZero p] (R : ZMod p → ZMod p → ZMod p)
    (q β : ZMod p) (r t u L : ℕ) (d η ε : ℝ)
    (hc : L * (clusterBad (boxPhase R q (r*t) (r*u)) d
      (((↑(r*t) : ZMod p)*↑(r*u))*β)).card ≤ 884*p^2)
    (he : phaseErr ((r : ZMod p)^3 * β) ≤ η)
    (hbound : (r:ℝ)*d + (t:ℝ)*u*η ≤ ε) :
    L * (clusterBad (boxPhase R ((r:ZMod p)*q) t u) ε 0).card ≤ 884*p^2 := by
  refine le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) hc
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! h
  have hscale : boxPhase R ((r : ZMod p)*q) t u z.1 z.2 =
      (r : ZMod p) * boxPhase R q (r*t) (r*u) z.1 z.2 := by
    simp only [boxPhase, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm]
  have hsplit : boxPhase R ((r : ZMod p)*q) t u z.1 z.2 - 0 =
      (r : ZMod p) * (boxPhase R q (r*t) (r*u) z.1 z.2 - ↑(r*t)*↑(r*u)*β) +
        ↑(t*u) * ((r : ZMod p)^3 * β) := by
    rw [hscale]
    push_cast
    ring
  have h₁ := (phaseErr_nat_mul r _).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have h₂ := (phaseErr_nat_mul (t*u) _).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [show ((t*u : ℕ) : ℝ) = (t:ℝ)*u from Nat.cast_mul t u] at h₂
  have hs := (phaseErr_add _ _).trans ((add_le_add h₁ h₂).trans hbound)
  rw [← hsplit] at hs
  exact (not_lt_of_ge hs) (mem_filter.mp hz).2

end Green9
