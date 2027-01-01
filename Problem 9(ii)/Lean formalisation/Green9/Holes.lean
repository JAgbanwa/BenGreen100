import Green9.TransposeSelection

namespace Green9
open Finset

/-- Count holes first on the chosen columns and then on their complement. -/
theorem holes_count {G : Type} [Fintype G] [DecidableEq G] (A : G → Finset G)
    (Y : Finset G) (L : ℕ) (hY : L * (univ \ Y).card ≤ 8*Fintype.card G)
    (hm : L * (∑ k, (Y \ A k).card) ≤ 2 * Fintype.card G * Y.card) :
    L * (∑ h, (univ \ trDom A h).card) ≤ 10 * (Fintype.card G)^2 := by
  have hc (s t : Finset G) : (s \ t).card = ∑ a ∈ s, if a ∉ t then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp
  have hswap : ∑ h, (univ \ trDom A h).card = ∑ k, (univ \ A k).card := by
    simp only [hc]
    rw [sum_comm]
    simp [trDom]
  have hrow (k : G) : (univ \ A k).card ≤ (Y \ A k).card + (univ \ Y).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    by_cases h : x ∈ Y
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hx).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  rw [hswap]
  calc
    _ ≤ L * (∑ k, ((Y \ A k).card + (univ \ Y).card)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun k _ => hrow k)
    _ = L * (∑ k, (Y \ A k).card) + Fintype.card G * (L * (univ \ Y).card) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
      ring
    _ ≤ 2 * Fintype.card G * Fintype.card G + Fintype.card G * (8 * Fintype.card G) :=
      Nat.add_le_add (hm.trans (Nat.mul_le_mul_left _ (card_le_univ Y)))
        (Nat.mul_le_mul_left _ hY)
    _ = _ := by ring

end Green9
