import Green9.RichRows

/-!
# Keeping columns with many neighbours among the selected rows

Discard columns with fewer than n/(8 D²) neighbours in the row set H.
At least half the guaranteed incidence count survives. For each retained
column and each row in H, at most n/(16 D²) of the neighbours fail the
common-neighbour condition from the row selection.
-/

namespace Green9
open Finset

theorem thick_columns {G : Type} [DecidableEq G] [Fintype G] [Nonempty G]
    (A : G → Finset G) (D : ℕ) (hD : 1 ≤ D)
    (hden : (Fintype.card G)^2 ≤ D * ∑ h, (A h).card)
    (hrows : ∀ a, (A a).Nonempty → Fintype.card G ≤ D * (A a).card) :
    ∃ H K : Finset G, Fintype.card G ≤ (16*D^2)*H.card ∧
      Fintype.card G ≤ (8*D^2)*K.card ∧
      (Fintype.card G)^2 ≤ (8*D^2) * (∑ a ∈ H, (A a ∩ K).card) ∧
      (∀ b ∈ H, ∀ k ∈ K, Fintype.card G ≤ (16*D^2) * (H.filter
        (fun a => k ∈ A a ∧ Fintype.card G ≤ (16*D^2*(16*D^2)) * (A a ∩ A b).card)).card) := by
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨H, _, hH, hne, hbad⟩ :=
    rich_rows A D (16*D^2) hD (by nlinarith) hden
  let F (k : G) := H.filter (fun a => k ∈ A a)
  let K := univ.filter (fun k => n ≤ 8*D^2 * (F k).card)
  have heq (T : Finset G) : ∑ k ∈ T, (F k).card = ∑ a ∈ H, (A a ∩ T).card := by
    have hc (k : G) : (F k).card = ∑ a ∈ H, if k ∈ A a then 1 else 0 := by
      simp only [F, sum_boole, Nat.cast_id]
    simp only [hc]
    rw [sum_comm]
    simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm T]
  have hfull : n^2 ≤ 4*D^2 * ∑ k, (F k).card := by
    rw [heq]
    simp only [inter_univ]
    calc
      _ = n * n := sq n
      _ ≤ 4*D*H.card * n := Nat.mul_le_mul_right _ hH
      _ = 4*D * ∑ _a ∈ H, n := by simp [Nat.mul_assoc]
      _ ≤ 4*D * ∑ a ∈ H, D * (A a).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun a ha => hrows a (hne a ha))
      _ = _ := by rw [← mul_sum]; ring
  have hout : 8*D^2 * (∑ k ∈ univ \ K, (F k).card) ≤ n^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _k ∈ univ \ K, n := by
        apply sum_le_sum
        intro k hk
        exact (lt_of_not_ge fun h => (mem_sdiff.mp hk).2
          (mem_filter.mpr ⟨mem_univ _, h⟩)).le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id, sq]
        exact Nat.mul_le_mul_right _ (card_le_univ _)
  have hmain : n^2 ≤ 8*D^2 * ∑ k ∈ K, (F k).card := by
    rw [← sum_sdiff (subset_univ K)] at hfull
    nlinarith only [hfull, hout]
  refine ⟨H, K, hH.trans (Nat.mul_le_mul_right _ (by nlinarith)), ?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hn
    rw [← sq, Nat.mul_assoc]
    apply hmain.trans
    apply Nat.mul_le_mul_left
    exact (sum_le_sum (s := K) (fun k _ => card_le_univ (F k))).trans_eq
      (by simp [n])
  · rw [← heq]
    exact hmain
  · intro b hb k hk
    let bad := H.filter (fun a => 16*D^2*(16*D^2) * (A a ∩ A b).card < n)
    let good := H.filter (fun a => k ∈ A a ∧ n ≤ 16*D^2*(16*D^2) * (A a ∩ A b).card)
    have hsub : F k ⊆ good ∪ bad := by
      intro a ha
      obtain ⟨ha', hka⟩ := mem_filter.mp ha
      rcases le_or_gt n (16*D^2*(16*D^2) * (A a ∩ A b).card) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨ha', hka, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha', h⟩)
    have hcard : (F k).card ≤ good.card + bad.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hk' : n ≤ 8*D^2 * (F k).card := (mem_filter.mp hk).2
    have hb' : 16*D^2 * bad.card ≤ n := hbad b hb
    change n ≤ 16*D^2 * good.card
    nlinarith only [hk', hb', Nat.mul_le_mul_left (16*D^2) hcard]

end Green9
