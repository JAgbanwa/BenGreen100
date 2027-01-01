import Green9.QuadExceptions

namespace Green9
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- At most twice as many points miss a set at one of two translates
as miss it at the first translate. -/
theorem translate_avoid (U : Finset G) (y : G) :
    (univ.filter (fun k : G => k ∉ U ∨ k+y ∉ U)).card ≤ 2*(univ \ U).card := by
  let V := univ.filter (fun k : G => k + y ∉ U)
  have hc : V.card ≤ (univ \ U).card := by
    apply card_le_card_of_injOn (fun k => k + y)
    · exact fun _ hk => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
    · exact fun _ _ _ _ h => add_right_cancel h
  have hs : univ.filter (fun k : G => k ∉ U ∨ k+y ∉ U) ⊆ (univ \ U) ∪ V := by
    intro k hk
    rcases (mem_filter.mp hk).2 with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

/-- Sum the exceptional sets, using the full group size for bad row pairs. -/
theorem popular_differences (A : G → Finset G) (x : G) {L : ℕ}
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2)
    (Bad : G → G → Finset G)
    (hbad : ∀ h h', goodPair A x h h' → L * (Bad h h').card ≤
      2 * (L * (univ \ (A (h+x) ∩ A h' ∩ A h ∩ A (h'+x))).card + Fintype.card G)) :
    L * (∑ z : G × G, (Bad z.1 z.2).card) ≤ 402*(Fintype.card G)^3 := by
  let n := Fintype.card G
  let T := univ.filter fun z : G × G => ¬ goodPair A x z.1 z.2
  let holes (z : G × G) :=
    (univ \ (A (z.1+x) ∩ A z.2 ∩ A z.1 ∩ A (z.2+x))).card
  have hpoint (z : G × G) : L * (Bad z.1 z.2).card ≤
      2 * (L * holes z + n) + (if ¬ goodPair A x z.1 z.2 then L * n else 0) := by
    by_cases h : goodPair A x z.1 z.2
    · exact (hbad _ _ h).trans (Nat.le_add_right _ _)
    · rw [if_pos h]
      exact (Nat.mul_le_mul_left L (card_le_univ _)).trans (Nat.le_add_left _ _)
  have hcount :
      (∑ z : G × G, if ¬ goodPair A x z.1 z.2 then L * n else 0) = L * T.card * n := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    change T.card * (L * n) = _
    ring
  have hn : (∑ _z : G × G, n) = n^3 := by
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_prod, n]
    ring
  rw [mul_sum]
  calc
    _ ≤ ∑ z : G × G, (2 * (L * holes z + n) +
        (if ¬ goodPair A x z.1 z.2 then L * n else 0)) := sum_le_sum fun z _ => hpoint z
    _ = 2 * (L * (∑ z, holes z) + n^3) + L * T.card * n := by
      rw [sum_add_distrib, hcount, ← mul_sum, sum_add_distrib, ← mul_sum, hn]
    _ ≤ 2 * (40 * n^3 + n^3) + 320 * n^2 * n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right (quad_holes A x hm) _))
        (Nat.mul_le_mul_right _ (quad_exceptions A x hm))
    _ = _ := by unfold n; ring

end Green9
