import Green9.Basic

/-!
# Counting the entries retained on a large set of columns

A row can lose at most the number of discarded columns. Summing this
bound and using the size of the original rectangle gives the stated
density of matching entries.
-/

namespace Green9
open Finset

theorem retained_count {G : Type} [Fintype G] [DecidableEq G]
    (A B : G → Finset G) (R R' : G → G → G) (H K H' : Finset G) (D L : ℕ)
    (hd : 1 ≤ D) (hl : 128*D^2 ≤ L)
    (hr : (Fintype.card G)^2 ≤ (8*D^2) * (∑ a ∈ H, (A a ∩ K).card))
    (hm : L * (K \ H').card ≤ 8 * K.card)
    (hkeep : ∀ a ∈ H, ∀ k ∈ A a, k ∈ H' → k ∈ B a ∧ R' a k = R a k) :
    (Fintype.card G)^2 ≤ (16*D^2) *
      (∑ a, ((A a ∩ B a).filter (fun k => R' a k = R a k)).card) := by
  -- Counting also works in the degenerate case D = 0.
  have _ := hd
  let n := Fintype.card G
  let T (a : G) := (A a ∩ B a).filter (fun k => R' a k = R a k)
  have hrow (a : G) (ha : a ∈ H) : (A a ∩ K).card ≤ (T a).card + (K \ H').card := by
    have hsub : A a ∩ K ⊆ T a ∪ (K \ H') := by
      intro k hk
      obtain ⟨hka, hkK⟩ := mem_inter.mp hk
      by_cases hk' : k ∈ H'
      · obtain ⟨hkb, he⟩ := hkeep a ha k hka hk'
        exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hka, hkb⟩, he⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hkK, hk'⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsum : (∑ a ∈ H, (A a ∩ K).card) ≤
      (∑ a, (T a).card) + H.card * (K \ H').card := by
    refine (sum_le_sum hrow).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id]
    exact Nat.add_le_add_right
      (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => Nat.zero_le _)) _
  have hcol : 16*D^2 * (K \ H').card ≤ n := by
    have h := (Nat.mul_le_mul_right (K \ H').card hl).trans
      (hm.trans (Nat.mul_le_mul_left 8 (card_le_univ K)))
    unfold n
    linarith only [h]
  have hloss : 16*D^2 * (H.card * (K \ H').card) ≤ n^2 := by
    rw [mul_left_comm, sq n]
    exact Nat.mul_le_mul (card_le_univ H) hcol
  change n^2 ≤ 8*D^2 * (∑ a ∈ H, (A a ∩ K).card) at hr
  change n^2 ≤ 16*D^2 * (∑ a, (T a).card)
  linarith only [hr.trans (Nat.mul_le_mul_left _ hsum), hloss]

end Green9
