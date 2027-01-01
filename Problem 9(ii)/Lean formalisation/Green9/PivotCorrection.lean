import Green9.PivotRelation
import Green9.PivotHeight

/-!
# Projection onto one more exact relation

A squared determinant removes any torsion obstruction. The correction
is a small multiple of the newly detected phase. The cofactors ensure
that old zero rows remain zero, also for composite moduli.
-/
namespace Green9
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}

def pivotStep (A : Matrix ι ι ℤ) (b : ℕ) := b*A.det.natAbs^2

def correction (A : Matrix ι ι ℤ) (b d : ℕ) (j i : ι) : ℤ :=
  (pivotStep A b:ℤ)^(d-1) * A.det * A.adjugate i j

def projectRow (A : Matrix ι ι ℤ) (b d : ℕ) (j : ι) (x : ι → ZMod p) (i : ι) :=
  (pivotStep A b:ZMod p)^d * x i -
    (correction A b d j i:ZMod p) * ((b:ZMod p) * pairing (A j) x)

theorem project_zero (A : Matrix ι ι ℤ) (b d : ℕ) (j : ι) (x : ι → ZMod p)
    (hd : 1 ≤ d) (i : ι) (hi : i = j ∨ pairing (A i) x = 0) :
    pairing (A i) (projectRow A b d j x) = 0 := by
  let q := pivotStep A b
  have hc : ∑ k, A i k * correction A b d j k =
      (q:ℤ)^(d-1)*A.det * (A.det * if i = j then 1 else 0) := by
    have hh := congrArg (fun M : Matrix ι ι ℤ => M i j) (Matrix.mul_adjugate A)
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,one_apply] at hh
    rw [← hh, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  let z := (b:ZMod p) * pairing (A j) x
  have hproj : pairing (A i) (projectRow A b d j x) =
      (q:ZMod p)^d * pairing (A i) x -
      ((∑ k, A i k * correction A b d j k : ℤ):ZMod p) * z := by
    rw [← pairing_scale]
    simp only [pairing,projectRow,q,mul_sub,sum_sub_distrib,Int.cast_sum,
      Int.cast_mul,sum_mul,mul_assoc,z]
  rw [hproj,hc]
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl,mul_one]
    have hq : (q:ZMod p) = b * (A.det:ZMod p)^2 := by
      unfold q pivotStep
      rw [Nat.cast_mul,sq_det_cast]
    have hpow : (q:ZMod p)^d = (q:ZMod p)^(d-1) * q := by
      rw [← pow_succ,Nat.sub_add_cancel hd]
    rw [hpow]
    simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hq]
    ring
  · rw [if_neg hij, mul_zero, mul_zero,Int.cast_zero,zero_mul,hi.resolve_left hij,
        mul_zero,sub_zero]

theorem correction_bound {K R : ℕ} (A : Matrix ι ι ℤ)
    (ha : SmallRows K A) (hn : Fintype.card ι ≤ K) (hk : 1 ≤ K)
    (hr : K^(21 * Fintype.card ι) ≤ R) (hR : 1 ≤ R)
    {b d : ℕ} (hb : b ≤ R) (hd : d ≤ 3) (j i : ι) :
    (correction A b d j i).natAbs ≤ R^8 := by
  have hu := (ha.det hn).trans hr
  have hq : pivotStep A b ≤ R^3 := by
    rw [show (3:ℕ) = 2+1 by decide,pow_succ',pivotStep]
    exact Nat.mul_le_mul hb (Nat.pow_le_pow_left hu _)
  rw [correction,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_cast]
  have hv := (ha.cofactor hk hn i j).trans hr
  calc
    _ ≤ (R^3)^2 * R * R := Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.pow_le_pow_left hq _).trans
        (Nat.pow_le_pow_right (by positivity) (by omega))) hu) hv
    _ = _ := by ring

end Green9
