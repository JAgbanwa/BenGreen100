import Green9.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Translating interval and box averages

Subtracting the two sums on intervals of length D leaves a difference
of two sums of length n. This identity also holds for n larger than D.
-/

namespace Green9
open Finset
open scoped BigOperators

theorem shift_mean (F : ℕ → ℝ) (D n : ℕ) (hD : 0 < D) (hf : ∀ i, |F i| ≤ 1) :
    |(𝔼 i : Fin D, F i.val) - (𝔼 i : Fin D, F (i.val+n))| ≤ 2*(n:ℝ)/D := by
  have he : (∑ i ∈ range D, F i) - (∑ i ∈ range D, F (n+i)) =
      ∑ i ∈ range n, (F i - F (D+i)) := by
    have h := sum_range_add F n D
    rw [Nat.add_comm n D] at h
    rw [sum_sub_distrib]
    linarith only [h, sum_range_add F D n]
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sub_div,
    abs_div, abs_of_pos hp, Nat.add_comm _ n]
  rw [Fin.sum_univ_eq_sum_range F D, Fin.sum_univ_eq_sum_range (fun i => F (n+i)) D, he]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    _ ≤ ∑ i ∈ range n, |F i - F (D+i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, (1 + 1 : ℝ) :=
      sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hf i) (hf (D+i)))
    _ = _ := by simp; ring

theorem shift_mean_pair (F : ℕ → ℕ → ℝ) (D m n : ℕ) (hD : 0 < D)
    (hf : ∀ i j, |F i j| ≤ 1) :
    |(𝔼 z : Fin D × Fin D, F z.1.val z.2.val) -
      (𝔼 z : Fin D × Fin D, F (z.1.val+m) (z.2.val+n))| ≤ 2*((m:ℝ)+n)/D := by
  haveI : NeZero D := ⟨hD.ne'⟩
  let G (i : ℕ) := 𝔼 j : Fin D, F i j.val
  have hg (i : ℕ) : |G i| ≤ 1 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun j _ => hf i j.val)
  have hn : |(𝔼 i : Fin D, G (i.val+m)) -
      (𝔼 i : Fin D, 𝔼 j : Fin D, F (i.val+m) (j.val+n))| ≤ 2*(n:ℝ)/D := by
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ =>
      shift_mean (F (i.val+m)) D n hD (hf _))
  rw [← univ_product_univ, expect_product, expect_product, mul_add, add_div]
  exact (abs_sub_le _ (𝔼 i : Fin D, G (i.val+m)) _).trans
    (add_le_add (shift_mean G D m hD hg) hn)

end Green9
