import Green9.PowerHits
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# An exact relation in a cyclic group of arbitrary order

The adjugate identity is used over the integers before reduction. A
nonzero detected phase after dilation by the squared determinant must
use at least one of the rows that has not already been annihilated.
-/
namespace Green9
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}

def pairing (u : ι → ℤ) (a : ι → ZMod p) := ∑ i, (u i:ZMod p) * a i

omit [DecidableEq ι] in
theorem pairing_scale (u : ι → ℤ) (a : ι → ZMod p) (x : ZMod p) :
    pairing u (fun i => x * a i) = x * pairing u a := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sq_det_cast (z : ℤ) :
    ((↑(z.natAbs^2) : ZMod p)) = (z:ZMod p)^2 := by
  exact_mod_cast (congrArg (Int.cast : ℤ → ZMod p) (Int.natAbs_sq z))

theorem replace_det (A : Matrix ι ι ℤ) (j : ι) (u : ι → ℤ) :
    (A.updateRow j u).det = ∑ i, u i * A.adjugate i j := by
  rw [det_eq_sum_mul_adjugate_row _ j,updateRow_self]
  refine sum_congr rfl fun i _ => ?_
  have h (v : ι → ℤ) : (A.updateRow j u).updateRow j v = A.updateRow j v := by
    ext k l
    by_cases hk : k = j
    · subst k
      simp only [updateRow_self]
    · simp only [updateRow_ne hk]
  rw [adjugate_apply,adjugate_apply,h]

theorem det_resolve (A : Matrix ι ι ℤ) (u : ι → ℤ) (a : ι → ZMod p) :
    ∑ j, ((A.updateRow j u).det : ZMod p) * pairing (A j) a =
      (A.det : ZMod p) * pairing u a := by
  have hh (i : ι) : ∑ j, (A.adjugate i j : ZMod p) * pairing (A j) a =
      (A.det : ZMod p) * a i := by
    have hc (j : ι) : (A.adjugate i j : ZMod p) * pairing (A j) a =
        ∑ k, ((A.adjugate i j * A j k:ℤ):ZMod p) * a k := by
      simp only [pairing,mul_sum,Int.cast_mul,mul_assoc]
    simp only [hc]
    rw [sum_comm]
    simp only [← sum_mul,← Int.cast_sum,← Matrix.mul_apply,adjugate_mul,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp
  simp only [replace_det,Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,hh]
  rw [pairing,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem find_pivot (A : Matrix ι ι ℤ) (u : ι → ℤ) (a : ι → ZMod p)
    {d : ℕ} (hd : 1 ≤ d)
    (hu : pairing u (fun i => (↑(A.det.natAbs^2) : ZMod p)^d * a i) ≠ 0) :
    ∃ j, pairing (A j) a ≠ 0 ∧ (A.updateRow j u).det ≠ 0 := by
  by_contra! h
  have he : (A.det : ZMod p) * pairing u a = 0 := by
    rw [← det_resolve]
    apply sum_eq_zero
    intro j _
    by_cases hj : pairing (A j) a = 0
    · rw [hj,mul_zero]
    · rw [h j hj,Int.cast_zero,zero_mul]
  apply hu
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pairing_scale,sq_det_cast,pow_add,pow_one,mul_comm _ (_^m),mul_assoc,sq,mul_assoc,he]
  simp

end Green9
