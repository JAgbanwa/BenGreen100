import Green9.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Translating a finite square window

A translation with zero padding is bounded above by a cyclic translation
for nonnegative entries. The discarded part of the window lies in the
union of two strips, one for each coordinate.
-/

namespace Green9
open Finset
open scoped BigOperators

noncomputable def cutMean (D : ℕ) (g : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  𝔼 z : Fin D × Fin D, if z.1.val+m < D ∧ z.2.val+n < D then
    g (z.1.val+m) (z.2.val+n) else 0

theorem cut_mean_nonneg_le (D : ℕ) (g : ℕ → ℕ → ℝ) (m n : ℕ)
    (hD : 0 < D) (hg : ∀ i j, 0 ≤ g i j) :
    cutMean D g m n ≤ 𝔼 z : Fin D × Fin D, g z.1.val z.2.val := by
  haveI : NeZero D := ⟨hD.ne'⟩
  let e := Equiv.addRight ((m : Fin D), (n : Fin D))
  have hval (x : Fin D) (a : ℕ) (h : x.val+a < D) : (x + (a : Fin D)).val = x.val+a := by
    have ha : (a : Fin D).val = a := (Fin.val_natCast a D).trans (Nat.mod_eq_of_lt (by omega))
    exact (Fin.val_add_eq_of_add_lt (by rw [ha]; exact h)).trans (by rw [ha])
  calc
    _ ≤ 𝔼 z, g (e z).1.val (e z).2.val := by
      apply expect_le_expect
      intro z _
      split
      · next h =>
          change g (z.1.val+m) (z.2.val+n) ≤ g (z.1 + (m : Fin D)).val (z.2 + (n : Fin D)).val
          rw [hval _ _ h.1, hval _ _ h.2]
      · exact hg _ _
    _ = _ := Fintype.expect_equiv e _ _ (fun _ => rfl)

private theorem outside_one (D m : ℕ) :
    (𝔼 i : Fin D, if i.val+m < D then (0 : ℝ) else 1) ≤ (m : ℝ)/D := by
  let T := univ.filter (fun i : Fin D => ¬ i.val+m < D)
  have hc : T.card ≤ (range m).card := by
    apply card_le_card_of_injOn (fun i : Fin D => i.val+m-D)
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    · intro i hi j hj he
      change i.val+m-D = j.val+m-D at he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      exact Fin.ext (by omega)
  rw [card_range] at hc
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ i : Fin D, if ¬ i.val+m < D then (1 : ℝ) else 0 := by simp only [ite_not]
    _ = (T.card : ℝ) := sum_boole _ _
    _ ≤ _ := Nat.cast_le.mpr hc

theorem outside_mean (D m n : ℕ) (hD : 0 < D) :
    (𝔼 z : Fin D × Fin D, if z.1.val+m < D ∧ z.2.val+n < D then (0:ℝ) else 1) ≤
      ((m:ℝ)+n)/D := by
  haveI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  let r (a : ℕ) (i : Fin D) := if i.val+a < D then (0 : ℝ) else 1
  calc
    _ ≤ 𝔼 z : Fin D × Fin D, (r m z.1 + r n z.2) := by
      apply expect_le_expect
      intro z _
      by_cases hm : z.1.val+m < D <;> by_cases hn : z.2.val+n < D <;> norm_num [r, hm, hn]
    _ = (𝔼 i, r m i) + (𝔼 i, r n i) := by
      rw [← univ_product_univ, expect_product]
      simp only [expect_add_distrib, Fintype.expect_const]
    _ ≤ (m:ℝ)/D + (n:ℝ)/D := add_le_add (outside_one D m) (outside_one D n)
    _ = _ := (add_div _ _ _).symm

end Green9
