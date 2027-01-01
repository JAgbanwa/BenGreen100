import Green9.ShiftCover

/-!
# Assigning shifts for completion of a matrix

A first family of shifts chooses a reference row for each index,
leaving rows already in H unchanged. A second family reaches rows
with large intersections with their reference at the specified
columns. The two error budgets bound the total number of holes.
-/

namespace Green9
open Finset

private theorem reach {G I : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    [DecidableEq I] (base : I → G) (A : I → Finset G) (E : Finset I)
    (D L : ℕ) (hd : 1 ≤ D) (hA : ∀ i ∈ E, Fintype.card G ≤ D * (A i).card) :
    ∃ T : Finset G, T.card ≤ L*D ∧
      L * (E.filter (fun i => ¬ ∃ t ∈ T, base i + t ∈ A i)).card ≤ E.card := by
  let R (i : I) := univ.filter (fun t => base i + t ∈ A i)
  have hr (i) (hi : i ∈ E) : Fintype.card G ≤ D * (R i).card := by
    unfold R
    rw [shifted_card]
    exact hA i hi
  obtain ⟨T, ht, hm⟩ := shift_cover R E D hd hr (L*D)
  refine ⟨T, ht, ?_⟩
  have he : E.filter (fun i => ¬ ∃ t ∈ T, base i + t ∈ A i) =
      E.filter (fun i => Disjoint T (R i)) := by
    ext i
    simp [disjoint_left, R]
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← Nat.mul_assoc, Nat.mul_comm D L]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right (L*D) D)).trans hm

private theorem assignment_holes_count {G : Type} [Fintype G] [DecidableEq G]
    (K R : Finset G) (U : G → Finset G) (X : Finset (G × G))
    (hX : ∀ h ∉ R, ∀ k ∈ K, k ∉ U h → (h,k) ∈ X) :
    (∑ h, (K \ U h).card) ≤ R.card * K.card + X.card := by
  let M := (univ ×ˢ K).filter (fun z : G × G => z.2 ∉ U z.1)
  have hs : M.card = ∑ h, (K \ U h).card := by
    calc
      _ = ∑ z ∈ (univ ×ˢ K), if z.2 ∉ U z.1 then (1 : ℕ) else 0 := by
        simp only [M, sum_boole, Nat.cast_id]
      _ = _ := by
        rw [sum_product]
        apply sum_congr rfl
        intro h _
        have he : K.filter (fun k => k ∉ U h) = K \ U h := by ext; simp
        simp only [sum_boole, Nat.cast_id, he]
  have hsub : M ⊆ (R ×ˢ K) ∪ X := by
    rintro ⟨h, k⟩ hz
    obtain ⟨hmem, hmiss⟩ := mem_filter.mp hz
    have hk : k ∈ K := (mem_product.mp hmem).2
    by_cases hr : h ∈ R
    · exact mem_union_left _ (mem_product.mpr ⟨hr, hk⟩)
    · exact mem_union_right _ (hX h hr k hk hmiss)
  rw [← hs, ← card_product]
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Resolve all but at most a fraction 2/L of the requested entries using
a reference row per index and a common set of at most 2LD+1 shifts. -/
theorem shift_assignment {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (H K : Finset G) (A : G → Finset G) (D B L : ℕ)
    (hd : 1 ≤ D) (_hb : 1 ≤ B) (_hl : 1 ≤ L)
    (hh : Fintype.card G ≤ D * H.card)
    (hgood : ∀ b ∈ H, ∀ k ∈ K, Fintype.card G ≤ D *
      (H.filter (fun a => k ∈ A a ∧ Fintype.card G ≤ B * (A a ∩ A b).card)).card) :
    ∃ (T : Finset G) (b : G → G) (U : G → Finset G),
      0 ∈ T ∧ T.card ≤ 2*(L*D)+1 ∧ (∀ h ∈ H, b h = h) ∧ (∀ h, b h - h ∈ T) ∧
      (∀ h, U h ⊆ K) ∧
      (∀ h k, k ∈ U h → ∃ t ∈ T, k ∈ A (h+t) ∧
        Fintype.card G ≤ B * (A (h+t) ∩ A (b h)).card) ∧
      L * (∑ h, (K \ U h).card) ≤ 2 * Fintype.card G * K.card := by
  -- The covering estimate itself also works at B = 0 or L = 0.
  obtain ⟨T₁, ht₁, hmiss₁⟩ :=
    reach (fun h : G => h) (fun _ => H) univ D L hd (fun _ _ => hh)
  let R := univ.filter (fun h : G => ¬ ∃ t ∈ T₁, h+t ∈ H)
  have hr : L * R.card ≤ Fintype.card G := hmiss₁.trans_eq card_univ
  have href (h : G) : ∃ b : G, (h ∈ H → b = h) ∧ b - h ∈ insert 0 T₁ ∧
      (h ∉ R → b ∈ H) := by
    by_cases hH : h ∈ H
    · exact ⟨h, fun _ => rfl, by simp, fun _ => hH⟩
    by_cases hR : h ∈ R
    · exact ⟨h, fun _ => rfl, by simp, fun hn => (hn hR).elim⟩
    obtain ⟨t, ht, hhit⟩ : ∃ t ∈ T₁, h+t ∈ H := by
      by_contra hn
      exact hR (mem_filter.mpr ⟨mem_univ _, hn⟩)
    exact ⟨h+t, fun hi => (hH hi).elim, by simpa using mem_insert_of_mem ht,
      fun _ => hhit⟩
  choose b hb₁ hb₂ hb₃ using href
  let Q := (univ \ R) ×ˢ K
  let W (z : G × G) := H.filter (fun a => z.2 ∈ A a ∧
    Fintype.card G ≤ B * (A a ∩ A (b z.1)).card)
  have hw (z : G × G) (hz : z ∈ Q) : Fintype.card G ≤ D * (W z).card := by
    obtain ⟨hhz, hkz⟩ := mem_product.mp hz
    exact hgood (b z.1) (hb₃ _ (mem_sdiff.mp hhz).2) z.2 hkz
  obtain ⟨T₂, ht₂, hmiss₂⟩ := reach Prod.fst W Q D L hd hw
  let X := Q.filter (fun z => ¬ ∃ t ∈ T₂, z.1 + t ∈ W z)
  let T := insert 0 (T₁ ∪ T₂)
  let U (h : G) := K.filter (fun k => h ∉ R ∧ ∃ t ∈ T₂, h+t ∈ W (h,k))
  refine ⟨T, b, U, mem_insert_self _ _, ?_, hb₁, ?_, fun _ => filter_subset _ _, ?_, ?_⟩
  · have hc : (T₁ ∪ T₂).card ≤ L*D + L*D :=
      (card_union_le _ _).trans (Nat.add_le_add ht₁ ht₂)
    rw [two_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right hc 1)
  · intro h
    rcases mem_insert.mp (hb₂ h) with hz | ht
    · exact mem_insert.mpr (Or.inl hz)
    · exact mem_insert_of_mem (mem_union_left _ ht)
  · intro h k hk
    obtain ⟨t, ht, ha⟩ := (mem_filter.mp hk).2.2
    exact ⟨t, mem_insert_of_mem (mem_union_right _ ht), (mem_filter.mp ha).2⟩
  · have hholes := assignment_holes_count K R U X (by
      intro h hR k hk hmiss
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hR⟩, hk⟩, ?_⟩
      intro he
      exact hmiss (mem_filter.mpr ⟨hk, hR, he⟩))
    have hx : L * X.card ≤ Fintype.card G * K.card := by
      refine hmiss₂.trans ?_
      unfold Q
      rw [card_product]
      exact Nat.mul_le_mul_right _ (card_le_univ _)
    calc
      _ ≤ L * (R.card * K.card + X.card) := Nat.mul_le_mul_left _ hholes
      _ = L * R.card * K.card + L * X.card := by rw [Nat.mul_add, Nat.mul_assoc]
      _ ≤ Fintype.card G * K.card + Fintype.card G * K.card :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hr) hx
      _ = _ := by ring

end Green9
