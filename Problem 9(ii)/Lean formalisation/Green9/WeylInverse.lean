import Green9.WeylLift

/-!
# An inverse Weyl inequality for monomials of degree two or three

All constants are uniform in the cyclic modulus and no field structure
is used. The starting index in the monomial sum is one.
-/
namespace Green9
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

namespace Weyl

variable {p : ℕ} [NeZero p]

def linear (a b : ZMod p) (j : ℕ) := ZMod.stdAddChar (((j+1:ℕ):ZMod p)*a+b)
def quadratic (a b c : ZMod p) (j : ℕ) :=
  ZMod.stdAddChar (((j+1:ℕ):ZMod p)^2*a+((j+1:ℕ):ZMod p)*b+c)
def cubic (a : ZMod p) (j : ℕ) := ZMod.stdAddChar (((j+1:ℕ):ZMod p)^3*a)

theorem linear_inverse (a b : ZMod p) : Inverse 1 2 a (linear a b) := by
  intro N K _ hk hs
  have he (j : ℕ) : linear a b j * (ZMod.stdAddChar a - 1) =
      linear a b (j+1) - linear a b j := by
    unfold linear
    rw [mul_sub,mul_one,← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring
  have htel : ‖∑ j ∈ range N, linear a b j‖ * phaseErr a ≤ 2 := by
    unfold phaseErr
    rw [← norm_mul,sum_mul]
    simp_rw [he]
    rw [sum_range_sub]
    apply (norm_sub_le _ _).trans
    unfold linear
    rw [norm_char,norm_char]
    norm_num
  have hk₀ : 0 ≤ K := by linarith
  refine ⟨1,le_rfl,by rw [Nat.cast_one]; nlinarith,?_⟩
  rw [Nat.cast_one,one_mul,pow_one]
  calc
    _ ≤ K * ‖∑ j ∈ range N, linear a b j‖ * phaseErr a :=
      mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ K * 2 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htel hk₀
    _ ≤ K^2 := by nlinarith

theorem quadratic_inverse (a b c : ZMod p) : Inverse 2 300 a (quadratic a b c) := by
  apply differencing_step (d := 1) (C := 2) le_rfl (by decide) (by decide)
  · intro j
    exact (norm_char _).le
  intro h
  have he : delta (quadratic a b c) h =
      linear ((h:ZMod p)* ((1+1:ℕ):ZMod p)*a) ((h:ZMod p)^2*a+(h:ZMod p)*b) := by
    funext j
    unfold delta quadratic linear
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact linear_inverse _ _

theorem cubic_inverse (a : ZMod p) : Inverse 3 40000 a (cubic a) := by
  apply differencing_step (d := 2) (C := 300) (by decide) le_rfl (by decide)
  · intro j
    exact (norm_char _).le
  intro h
  have he : delta (cubic a) h =
      quadratic ((h:ZMod p)* ((2+1:ℕ):ZMod p)*a) (3*(h:ZMod p)^2*a) ((h:ZMod p)^3*a) := by
    funext j
    unfold delta cubic quadratic
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact quadratic_inverse _ _ _

end Weyl

theorem weyl_inverse {p N d : ℕ} [NeZero p] {K : ℝ} (a : ZMod p)
    (hd : d=2 ∨ d=3) (hN : 0 < N) (hK : 2 ≤ K)
    (h : (N:ℝ) ≤ K * ‖∑ j ∈ range N, ZMod.stdAddChar (((j+1:ℕ):ZMod p)^d * a)‖) :
    ∃ b : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ K^40000 ∧ (N:ℝ)^d * phaseErr ((b:ZMod p)*a) ≤ K^40000 := by
  rcases hd with rfl | rfl
  · have hs : (N:ℝ) ≤ K * ‖∑ j ∈ range N, Weyl.quadratic a 0 0 j‖ := by
      simpa only [Weyl.quadratic,mul_zero,add_zero] using h
    obtain ⟨b,hb,hb',he⟩ := Weyl.quadratic_inverse a 0 0 N K hN hK hs
    have hc : K^300 ≤ K^40000 :=
      pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 300 ≤ 40000)
    exact ⟨b,hb,hb'.trans hc,he.trans hc⟩
  · exact Weyl.cubic_inverse a N K hN hK h

end
end Green9
