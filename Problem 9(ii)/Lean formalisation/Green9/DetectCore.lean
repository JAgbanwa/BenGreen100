import Green9.DefectIteration

/-!
# Detecting negative correlations

If a probability-weighted combination of unit vectors is small, some
two distinct vectors must have a sufficiently negative inner product.
We work with unnormalized sums of complex phases.
-/

namespace Green9.Detect
noncomputable section
open Finset
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] {β : Type} [Fintype β]

theorem negative_pair {N D : ℝ} (hn : 0 < N) (hd : 4 * Fintype.card β ≤ D)
    (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (W : β → β → ℝ) (hdiag : ∀ i, W i i = N)
    (hb : D * (∑ i, ∑ j, w i * w j * W i j) ≤ N) :
    ∃ i j, D * W i j < -N := by
  by_contra! h
  have hh (i : β) : w i ^ 2 * (D*N) ≤
      ∑ j, w i * w j * (D * W i j + N) := by
    refine le_trans ?_ (single_le_sum (f := fun j => w i * w j * (D * W i j + N))
      (fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (by linarith [h i j])) (mem_univ i))
    simp only [sq, hdiag]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn.le) (mul_self_nonneg _)
  have he (i j : β) : w i * w j * (D * W i j + N) =
      D * (w i * w j * W i j) + w i * w j * N := by ring
  have hsum : (∑ i, w i ^ 2) * (D*N) ≤ N+N := by
    rw [sum_mul]
    refine le_trans (sum_le_sum (fun i _ => hh i)) ?_
    simp only [he, sum_add_distrib, ← mul_sum, ← sum_mul, hs, mul_one, one_mul]
    exact add_le_add hb le_rfl
  have hc : 1 ≤ (Fintype.card β : ℝ) * (∑ i, w i ^ 2) := by
    simpa [hs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : β => (1:ℝ)) w
  have hs' : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hl : 4 * N ≤ (∑ i, w i ^ 2) * (D*N) := by
    calc
      _ ≤ 4 * ((Fintype.card β : ℝ) * (∑ i, w i ^ 2)) * N := by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) hn.le
      _ = (∑ i, w i ^ 2) * (4 * Fintype.card β * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hn.le) hs'
  linarith

theorem norm_sq (w : β → ℝ) (v : β → ZMod p) (t : ZMod p) :
    ‖∑ i, (w i : ℂ) * ZMod.stdAddChar (t*v i)‖^2 =
    ∑ i, ∑ j, w i * w j * (ZMod.stdAddChar (t*(v i-v j))).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem detect {N : ℕ} {D : ℝ} (hn : 1 ≤ N) (hd : 4 * Fintype.card β ≤ D)
    (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v : β → ZMod p) (t : ℕ → ZMod p)
    (hb : ∀ k ∈ range N, D * ‖∑ i, (w i : ℂ) * ZMod.stdAddChar (t k*v i)‖^2 ≤ 1) :
    ∃ i j, D * (∑ k ∈ range N, ZMod.stdAddChar (t k * (v i-v j))).re < -(N:ℝ) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  refine negative_pair hn' hd w hw hs
    (fun i j => (∑ k ∈ range N, ZMod.stdAddChar (t k * (v i-v j))).re) ?_ ?_
  · intro i
    simp
  · have hsum := sum_le_sum hb
    simp only [norm_sq, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    rw [sum_comm] at hsum
    simp only [Complex.re_sum, mul_sum]
    simp only [mul_sum] at hsum
    convert hsum using 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]

theorem phase_large {N d : ℕ} {D : ℝ} (hd : 0 ≤ D) (v : ZMod p)
    (hn : D * (∑ j ∈ range N, ZMod.stdAddChar (((j+1:ℕ):ZMod p)^d * v)).re < -(N:ℝ)) :
    (N:ℝ) ≤ D * ‖∑ j ∈ range N, ZMod.stdAddChar (((j+1:ℕ):ZMod p)^d * v)‖ ∧
      1 ≤ (N:ℝ)^d * phaseErr v := by
  let W := ∑ j ∈ range N, ZMod.stdAddChar (((j+1:ℕ):ZMod p)^d * v)
  change D * W.re < -(N:ℝ) at hn
  constructor
  · have he := mul_le_mul_of_nonneg_left ((neg_le_abs W.re).trans (Complex.abs_re_le_norm W)) hd
    change (N:ℝ) ≤ D * ‖W‖
    linarith
  by_contra! h
  have hw : 0 ≤ W.re := by
    unfold W
    rw [Complex.re_sum]
    refine sum_nonneg fun j hj => ?_
    have hj' : j+1 ≤ N := mem_range.mp hj
    have hph : phaseErr (((j+1:ℕ):ZMod p)^d * v) ≤ 1 := by
      rw [← Nat.cast_pow]
      refine le_trans (phaseErr_nat_mul _ _) (le_trans ?_ h.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left hj' d)
        (norm_nonneg _)
    have hnorm := Complex.abs_re_le_norm (ZMod.stdAddChar (((j+1:ℕ):ZMod p)^d * v) - 1)
    rw [Complex.sub_re, Complex.one_re] at hnorm
    linarith [(neg_le_abs _).trans (hnorm.trans hph)]
  exact (not_lt_of_ge ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans (mul_nonneg hd hw))) hn

end
end Green9.Detect
