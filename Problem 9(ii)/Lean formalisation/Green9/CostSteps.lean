import Green9.PowerBudget
import Green9.Cost
import Green9.RateBounds

/-! # Growth of the simultaneous steps -/
namespace Green9

macro "cost_arith" : tactic => 
  `(tactic| repeat' first
    | assumption
    | exact Cost.input
    | exact Cost.length
    | (apply Cost.const; positivity)
    | (apply Cost.scale; assumption)
    | exact Cost.input.scale
    | apply Cost.add
    | apply Cost.mul
    | apply Cost.ceil
    | apply Cost.pow
    | apply Cost.raise)

macro "cost_clean" : tactic =>
  `(tactic| simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
    div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow,one_mul,mul_one])

namespace Cost
variable {n M N L J A : ScaleInput → ℕ} {ε : ScaleInput → ℝ}

theorem hit (hn : PolyCost fun x => (n x:ℝ))
    (he : LengthCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (hitBound (n x) (ε x) : ℝ) := by
  simp only [hitBound_eq,Nat.cast_pow]
  apply Cost.raise
  · unfold resolution
    cost_clean
    cost_arith
  · cost_clean
    cost_arith

theorem line (hm : PolyCost fun x => (M x:ℝ)) (hn : PolyCost fun x => (n x:ℝ))
    (hN : LengthCost fun x => (N x:ℝ)) (he : LengthCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (lineBound (M x) (n x) (N x) (ε x) : ℝ) := by
  let B (x : ScaleInput) := hitBound (n x) (share (ε x/2) (N x))
  have hb : LengthCost fun x => (B x:ℝ) := by
    apply hit hn
    unfold share
    cost_clean
    cost_arith
  change LengthCost (fun x => ((B x * height (ε x/2) ((B x:ℝ)*B x*N x)^(n x*M x^2) : ℕ):ℝ))
  rw [show (fun x => ((B x * height (ε x/2) ((B x:ℝ)*B x*N x)^(n x*M x^2) : ℕ):ℝ)) =
    (fun x => (B x:ℝ) * (height (ε x/2) ((B x:ℝ)*B x*N x):ℝ)^(n x*M x^2)) by
      funext x;rw [Nat.cast_mul,Nat.cast_pow]]
  apply hb.mul
  apply Cost.raise
  · unfold height
    cost_clean
    cost_arith
  · cost_clean
    cost_arith

end Cost
end Green9
