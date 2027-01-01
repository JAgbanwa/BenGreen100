import Green9.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Sampling a bounded family with a penalty

Each new sample adds at most five to the sum of the mean squared
unnormalised error and the total normalised penalty. The cross term
vanishes on averaging over the next sample.
-/

namespace Green9
open Finset
open scoped BigOperators

variable {α X : Type*} [Fintype α] [Nonempty α] [Fintype X] [Nonempty X]

private theorem empirical_raw (C : α → X → ℝ) (g : α → ℝ)
    (hc : ∀ x, (𝔼 a, C a x) = 0) (hs : ∀ a x, (C a x)^2 ≤ 4)
    (hg : (𝔼 a, g a) ≤ 1) (K : ℕ) :
    ∃ z : Fin K → α,
      (𝔼 x, (∑ j, C (z j) x)^2) + (∑ j, g (z j)) ≤ 5*(K:ℝ) := by
  induction K with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ K ih =>
    obtain ⟨z,hz⟩ := ih
    let R (x : X) := ∑ j, C (z j) x
    have hpoint (x : X) : (𝔼 a, (C a x + R x)^2) ≤ 4 + (R x)^2 := by
      have hv : (𝔼 a, (C a x)^2) ≤ 4 := expect_le univ_nonempty fun a _ => hs a x
      simp only [add_sq, expect_add_distrib, ← expect_mul, ← mul_expect,
        Fintype.expect_const, hc, mul_zero, zero_mul, add_zero]
      exact add_le_add hv le_rfl
    let P (a : α) := (𝔼 x, (C a x + R x)^2) + g a
    have hp : (𝔼 a, P a) ≤ 4 + (𝔼 x, (R x)^2) + 1 := by
      unfold P
      rw [expect_add_distrib, expect_comm]
      apply add_le_add _ hg
      exact (expect_le_expect (fun x _ => hpoint x)).trans_eq (by
        rw [expect_add_distrib, Fintype.expect_const])
    obtain ⟨a, _, ha⟩ := exists_min_image univ P univ_nonempty
    have ha' := (le_expect univ_nonempty ha).trans hp
    refine ⟨Fin.cons a z, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    unfold P R at ha'
    linarith only [ha', hz]

/-- A sample with repetition controls both the average mark and the
mean squared error of the empirical average. -/
theorem empirical (F : α → X → ℝ) (g : α → ℝ) {d : ℝ} (hd : 0 < d)
    (hF : ∀ a x, |F a x| ≤ 1) (hg : ∀ a, 0 ≤ g a) (hm : (𝔼 a, g a) ≤ d)
    (K : ℕ) (hK : 0 < K) :
    ∃ z : Fin K → α, (𝔼 j, g (z j)) ≤ 5*d ∧
      (𝔼 x, ((𝔼 j, F (z j) x) - (𝔼 a, F a x))^2) ≤ 5/(K:ℝ) := by
  let C (a : α) (x : X) := F a x - (𝔼 b, F b x)
  have hc (x : X) : (𝔼 a, C a x) = 0 := by
    unfold C
    rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hs (a : α) (x : X) : (C a x)^2 ≤ 4 := by
    have hb : |𝔼 b, F b x| ≤ 1 := (abs_expect_le _ _).trans
      (expect_le univ_nonempty fun b _ => hF b x)
    have hu : |C a x| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hF a x) hb).trans_eq (by norm_num))
    nlinarith only [sq_abs (C a x), hu, abs_nonneg (C a x)]
  have hmark : (𝔼 a, g a / d) ≤ 1 := by
    rw [← expect_div]
    exact div_le_one_of_le₀ hm hd.le
  obtain ⟨z,hz⟩ := empirical_raw C (fun a => g a / d) hc hs hmark K
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  refine ⟨z, ?_, ?_⟩
  · have hpos : 0 ≤ 𝔼 x, (∑ j, C (z j) x)^2 := expect_nonneg fun _ _ => sq_nonneg _
    have hsum : (∑ j, g (z j) / d) ≤ 5*(K:ℝ) := (le_add_of_nonneg_left hpos).trans hz
    simp only [div_eq_mul_inv, ← sum_mul] at hsum
    rw [← div_eq_mul_inv, div_le_iff₀ hd] at hsum
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hk]
    exact hsum.trans_eq (by ring)
  · have hpos : 0 ≤ ∑ j, g (z j) / d :=
      sum_nonneg fun j _ => div_nonneg (hg _) hd.le
    have hsum : (𝔼 x, (∑ j, C (z j) x)^2) ≤ 5*(K:ℝ) :=
      (le_add_of_nonneg_right hpos).trans hz
    have he (x : X) : (𝔼 j, F (z j) x) - (𝔼 a, F a x) =
        (∑ j, C (z j) x)/(K:ℝ) := by
      haveI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
      have hc' : (𝔼 j, C (z j) x) = (𝔼 j, F (z j) x) - (𝔼 a, F a x) := by
        unfold C
        rw [expect_sub_distrib, Fintype.expect_const]
      rw [← hc', Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [he, div_pow, ← expect_div]
    refine (div_le_div_of_nonneg_right hsum (sq_nonneg _)).trans_eq ?_
    field_simp
    ring

end Green9
