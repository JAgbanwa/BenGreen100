import Green9.QuadTemplates
import Green9.Offsets

/-!
# Common offsets for four-row defects

For each template one list works for all the quadruples it represents.
At most a 1/Z fraction of columns is exceptional per quadruple.
-/

namespace Green9
open Finset

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem quad_offsets (A : G → Finset G) (R C : G → G → G) {M : ℕ}
    (hM : 0 < M) (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C)
    (Z : ℕ) (hZ : 0 < Z) :
    ∃ (T : Finset (Quad A)) (P : Quad A → Finset G), T.card ≤ 8*M^2 ∧
      (∀ j ∈ T, (graphFourfold (quadF R j)).card ≤ M^16 * Fintype.card G ∧
        (P j).card ≤ M^2*(8*M^34)*Z) ∧
      ∀ i : Quad A, ∃ j ∈ T,
        Z * ((quadU i).filter fun k => quadF R i k - quadF R j k ∉ P j).card ≤
          Fintype.card G := by
  obtain ⟨T, ht, hg, ho⟩ := quad_templates A R C hM hR hC hag
  choose P hp he using fun j : Quad A =>
    common_offsets (quadE C) (quadF R j) (M^2) (8*M^34) Z (by positivity) hZ (quadE_card hC)
  refine ⟨T, P, ht, fun j hj => ⟨hg j hj, hp j⟩, ?_⟩
  intro i
  obtain ⟨j, hj, hij⟩ := ho i
  exact ⟨j, hj, he j (quadF R i) (quadU i) (quad_mem hag i) hij⟩

omit [AddCommGroup G] in
/-- Four rows each missing at most one eighth of all columns share at
least half the columns. This estimate does not need the additive relation. -/
theorem quad_size (A : G → Finset G) {a b c d : G}
    (ha : 8 * (univ \ A a).card ≤ Fintype.card G)
    (hb : 8 * (univ \ A b).card ≤ Fintype.card G)
    (hc : 8 * (univ \ A c).card ≤ Fintype.card G)
    (hd : 8 * (univ \ A d).card ≤ Fintype.card G) :
    Fintype.card G ≤ 2 * (A a ∩ A b ∩ A c ∩ A d).card := by
  have split (S : Finset G) : (univ \ S).card + S.card = Fintype.card G :=
    (card_sdiff_add_card_eq_card (subset_univ S)).trans card_univ
  have inter (S T : Finset G) : S.card + T.card ≤ Fintype.card G + (S ∩ T).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_univ _) _
  linarith only
    [ha, hb, hc, hd, split (A a), split (A b), split (A c), split (A d), inter (A a) (A b),
     inter (A a ∩ A b) (A c), inter (A a ∩ A b ∩ A c) (A d)]

/-- Package the common-domain estimate with the additive relation. -/
theorem good_quad (A : G → Finset G) {a b c d : G} (h : a+b = c+d)
    (ha : 8 * (univ \ A a).card ≤ Fintype.card G)
    (hb : 8 * (univ \ A b).card ≤ Fintype.card G)
    (hc : 8 * (univ \ A c).card ≤ Fintype.card G)
    (hd : 8 * (univ \ A d).card ≤ Fintype.card G) :
    ∃ i : Quad A, i.val = (a,b,c,d) :=
  ⟨⟨(a,b,c,d),h,quad_size A ha hb hc hd⟩,rfl⟩

end Green9
