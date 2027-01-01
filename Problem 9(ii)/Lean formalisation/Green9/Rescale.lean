import Green9.Corrections
import Mathlib.Algebra.Field.ZMod

/-!
# Rescaling graph lines

The common translation cancels in a signed fourfold sum, leaving a
multiplication by the step in its first coordinate.
-/

namespace Green9
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem rescale_fourfold (f : ZMod p → ZMod p) (a q : ZMod p) (hq : q ≠ 0) :
    (graphFourfold (fun t => q * f (a + q*t))).card ≤ (graphFourfold f).card := by
  let F (z : ZMod p × ZMod p) := (q⁻¹ * z.1, q * z.2)
  have hs : graphFourfold (fun t => q * f (a + q*t)) ⊆ (graphFourfold f).image F := by
    intro z hz
    obtain ⟨⟨t,u,v,w⟩, _, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨_, mem_image.mpr
      ⟨(a+q*t, a+q*u, a+q*v, a+q*w), mem_univ _, rfl⟩, ?_⟩
    simp only [F, Prod.mk.injEq]
    constructor
    · rw [show (a+q*t) + (a+q*u) - ((a+q*v) + (a+q*w)) =
        q * (t + u - (v + w)) by ring, inv_mul_cancel_left₀ hq]
    · rw [mul_sub, mul_add, mul_add]
  exact (card_le_card hs).trans card_image_le

theorem boundary_control (R C : ZMod p → ZMod p → ZMod p) {M : ℕ}
    (hR : Lines M R) (hC : Lines M C) (a b q : ZMod p) (hq : q ≠ 0) :
    (graphFourfold (fun t => q * R a (b + q*t))).card ≤ M*p ∧
    (graphFourfold (fun t => q * C b (a + q*t))).card ≤ M*p := by
  exact ⟨(rescale_fourfold (R a) b q hq).trans (by simpa [ZMod.card] using hR a),
    (rescale_fourfold (C b) a q hq).trans (by simpa [ZMod.card] using hC b)⟩

end Green9
