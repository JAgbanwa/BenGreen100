import Green9.Extremal
import Green9.Model

/-!
# Record bounds for averaging cells

A cell inside the interval is a nonnegative multiple of the indicator of
an ordinary progression with a prescribed logarithmic length ratio.
Outside the interval any nonnegative weight is allowed. All correlations
and means use the ambient uniform measure on the cyclic group.
-/

namespace Green9
open Finset
open scoped BigOperators

/-- An admissible cell for an interval of length N and ratio bound D. -/
def GoodCell (N p : ℕ) [NeZero p] (D : ℝ) (u : ZMod p → ℝ) : Prop :=
  (∃ a d m : ℕ, 0 < d ∧ 1 ≤ m ∧ progression a d m ⊆ Finset.Icc 1 N ∧
    Real.log (2 * (N : ℝ)) / Real.log (2 * (m : ℝ)) ≤ D ∧
    ∃ w : ℝ, 0 ≤ w ∧ u = fun x => w * indicator p (progression a d m) x) ∨
  (∀ x, 0 ≤ u x ∧ (x.val ∈ Finset.Icc 1 N → u x = 0))

variable {N p : ℕ} [NeZero p] {D c : ℝ} {u : ZMod p → ℝ} {A : Finset ℕ}

theorem GoodCell.nonneg (hu : GoodCell N p D u) (x : ZMod p) : 0 ≤ u x := by
  rcases hu with ⟨a, d, m, _, _, _, _, w, hw, rfl⟩ | hext
  · apply mul_nonneg hw
    unfold indicator
    split <;> norm_num
  · exact (hext x).1

private lemma cell_sum_bound {a d m : ℕ} (hN : 2 ≤ N) (hp : 8 * N < p)
    (hc : 0 < c) (hr : IsRecord c N A)
    (hd : 0 < d) (hm : 1 ≤ m) (hP : progression a d m ⊆ Finset.Icc 1 N)
    (hratio : Real.log (2 * (N : ℝ)) / Real.log (2 * (m : ℝ)) ≤ D) :
    (∑ x : ZMod p, rescaled N p A x * indicator p (progression a d m) x) ≤
      D^c * (∑ x : ZMod p, indicator p (progression a d m) x) := by
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio' : 0 ≤ Real.log (2 * (N : ℝ)) / Real.log (2 * (m : ℝ)) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have hav := (hr.progression_average hd hm hP).trans
    (Real.rpow_le_rpow hratio' hratio hc.le)
  have hcard : 0 < ((progression a d m).card : ℝ) := by
    rw [progression_card hd]
    linarith
  have hsum := (div_le_iff₀ hcard).mp hav
  have hfilt : (progression a d m).filter (fun x => x ∈ A) = A ∩ progression a d m := by
    ext x
    simp [and_comm]
  rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, one_div, mul_comm] at hsum
  have hmul (x : ZMod p) : rescaled N p A x * indicator p (progression a d m) x =
      ((A.card : ℝ) / N)⁻¹ * indicator p (A ∩ progression a d m) x := by
    by_cases h₁ : x.val ∈ A <;> by_cases h₂ : x.val ∈ progression a d m <;>
      simp [rescaled, indicator, h₁, h₂]
  have hlt : N < p := by omega
  have hinter : A ∩ progression a d m ⊆ Finset.Icc 1 N :=
    (inter_subset_right).trans hP
  simp only [hmul]
  rw [← mul_sum, sum_indicator hlt hinter, sum_indicator hlt hP]
  exact hsum

private lemma exterior_corr_zero
    (hext : ∀ x, 0 ≤ u x ∧ (x.val ∈ Finset.Icc 1 N → u x = 0))
    (hA : A ⊆ Finset.Icc 1 N) :
    corr (rescaled N p A) u = 0 ∧ corr (indicator p (Finset.Icc 1 N)) u = 0 := by
  have h₁ (x : ZMod p) : rescaled N p A x * u x = 0 := by
    by_cases hx : x.val ∈ A
    · rw [(hext x).2 (hA hx), mul_zero]
    · simp [rescaled, indicator, hx]
  have h₂ (x : ZMod p) : indicator p (Finset.Icc 1 N) x * u x = 0 := by
    by_cases hx : x.val ∈ Finset.Icc 1 N
    · rw [(hext x).2 hx, mul_zero]
    · simp [indicator, hx]
  simp only [corr, h₁, h₂, expect_const_zero, and_self]

/-- Every admissible cell has rescaled mean at most D to the power c. -/
theorem GoodCell.local_mean (hu : GoodCell N p D u) (hN : 2 ≤ N) (hp : 8 * N < p)
    (hc : 0 < c) (hr : IsRecord c N A) (hD : 1 ≤ D) :
    corr (rescaled N p A) u ≤ D^c * (𝔼 x, u x) := by
  rcases hu with ⟨a, d, m, hd, hm, hP, hratio, w, hw, rfl⟩ | hext
  · have hs := cell_sum_bound hN hp hc hr hd hm hP hratio
    unfold corr
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    simp only [mul_left_comm (rescaled N p A _) w, ← mul_sum]
    rw [← mul_div_assoc, mul_left_comm (D^c) w]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hw) (by positivity)
  · rw [(exterior_corr_zero hext hr.1).1]
    exact mul_nonneg (zero_le_one.trans (Real.one_le_rpow hD hc.le))
      (expect_nonneg fun x _ => (hext x).1)

/-- The baseline indicator contributes exactly the cell mass inside the
interval. Both functions vanish on cells supported outside the interval. -/
theorem GoodCell.local_excess (hu : GoodCell N p D u) (hN : 2 ≤ N) (hp : 8 * N < p)
    (hc : 0 < c) (hr : IsRecord c N A) (hD : 1 ≤ D) :
    corr (rescaled N p A - indicator p (Finset.Icc 1 N)) u ≤
      (D^c - 1) * (𝔼 x, u x) := by
  have hmean := hu.local_mean hN hp hc hr hD
  have hsub : corr (rescaled N p A - indicator p (Finset.Icc 1 N)) u =
      corr (rescaled N p A) u - corr (indicator p (Finset.Icc 1 N)) u := by
    simp only [corr, Pi.sub_apply, sub_mul, expect_sub_distrib]
  rw [hsub]
  rcases hu with ⟨a, d, m, hd, hm, hP, hratio, w, hw, heq⟩ | hext
  · have hone : corr (indicator p (Finset.Icc 1 N)) u = 𝔼 x, u x := by
      unfold corr
      apply expect_congr rfl
      intro x _
      rw [heq]
      by_cases hx : x.val ∈ progression a d m
      · simp [indicator, hx, hP hx]
      · simp [indicator, hx]
    rw [hone, sub_mul, one_mul]
    exact sub_le_sub hmean le_rfl
  · obtain ⟨h₁, h₂⟩ := exterior_corr_zero hext hr.1
    rw [h₁, h₂, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow hD hc.le))
      (expect_nonneg fun x _ => (hext x).1)

end Green9
