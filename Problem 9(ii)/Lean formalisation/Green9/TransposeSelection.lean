import Green9.Basic

namespace Green9
open Finset

/-- Domain in the transposed incidence relation. -/
def trDom {G : Type} [DecidableEq G] [Fintype G] (A : G → Finset G) (k : G) : Finset G :=
  univ.filter (fun h => k ∈ A h)

private theorem fourth_bound {G : Type} [DecidableEq G] (K : Finset G) (f : G → ℕ)
    (n L : ℕ) (hn : 0 < n) (hm : L * (∑ a ∈ K, f a) ≤ 2 * n * K.card) :
    L * (K \ K.filter (fun a => 4 * f a ≤ n)).card ≤ 8 * K.card := by
  let T := K \ K.filter (fun a => 4 * f a ≤ n)
  have hc : n * T.card ≤ 4 * ∑ a ∈ K, f a := by
    calc
      _ = ∑ _a ∈ T, n := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ T, 4 * f a := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haK, ha'⟩ := mem_sdiff.mp ha
        exact (lt_of_not_ge fun h => ha' (mem_filter.mpr ⟨haK, h⟩)).le
      _ ≤ ∑ a ∈ K, 4 * f a :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = _ := (mul_sum _ _ _).symm
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = L * (n * T.card) := by change n * (L * T.card) = _; ring
    _ ≤ L * (4 * ∑ a ∈ K, f a) := Nat.mul_le_mul_left _ hc
    _ = 4 * (L * ∑ a ∈ K, f a) := by ring
    _ ≤ 4 * (2 * n * K.card) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

private theorem sdiff_count {G : Type} [DecidableEq G] (s t : Finset G) :
    (s \ t).card = ∑ a ∈ s, if a ∉ t then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext a
  simp

/-- Discard columns and rows missing more than a quarter of their entries.
Each surviving row then sees many columns sharing at least half the rows with
any specified surviving column. -/
theorem transpose_selection {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    (A : G → Finset G) (K : Finset G) (d L : ℕ) (hd : 1 ≤ d) (hl : 32 ≤ L)
    (hk : Fintype.card G ≤ d * K.card)
    (hm : L * (∑ h, (K \ A h).card) ≤ 2 * Fintype.card G * K.card) :
    ∃ H Y : Finset G, H ⊆ K ∧ Fintype.card G ≤ (4*d)*H.card ∧
      L * (K \ H).card ≤ 8 * K.card ∧ L * (univ \ Y).card ≤ 8 * Fintype.card G ∧
      (∀ b ∈ H, ∀ k ∈ Y, Fintype.card G ≤ (4*d) * (H.filter (fun a =>
        k ∈ trDom A a ∧ Fintype.card G ≤ 2 * (trDom A a ∩ trDom A b).card)).card) := by
  let n := Fintype.card G
  let X (a : G) := (univ \ trDom A a).card
  let H := K.filter (fun a => 4 * X a ≤ n)
  let Y := univ.filter (fun k => 4 * (K \ A k).card ≤ K.card)
  have hsum : ∑ a ∈ K, X a = ∑ h, (K \ A h).card := by
    simp only [X, sdiff_count]
    rw [sum_comm]
    simp [trDom]
  have hHK : H ⊆ K := filter_subset _ _
  have hH : L * (K \ H).card ≤ 8 * K.card := by
    apply fourth_bound K X n L Fintype.card_pos
    rw [hsum]
    exact hm
  have hY : L * (univ \ Y).card ≤ 8 * n := by
    have hK : 0 < K.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hk)
    have hY' := fourth_bound univ (fun k => (K \ A k).card) K.card L hK
    rw [card_univ] at hY'
    apply hY'
    rwa [mul_right_comm]
  have hsmall : 4 * (K \ H).card ≤ K.card := by
    linarith only [hH, Nat.mul_le_mul_right (K \ H).card hl]
  have hparts := card_sdiff_add_card_eq_card hHK
  have hscale {m : ℕ} (h : K.card ≤ 4 * m) : n ≤ 4 * d * m := by
    calc
      _ ≤ d * K.card := hk
      _ ≤ d * (4 * m) := mul_le_mul_of_nonneg_left h ((Nat.zero_le 1).trans hd)
      _ = _ := by ring
  refine ⟨H, Y, hHK, hscale (by omega), hH, hY, ?_⟩
  intro b hb k hky
  have hlarge (a : G) (ha : a ∈ H) : 3 * n ≤ 4 * (trDom A a).card := by
    have h1 : 4 * X a ≤ n := (mem_filter.mp ha).2
    have h2 : X a + (trDom A a).card = n := by
      unfold X n
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    omega
  have hint (a : G) (ha : a ∈ H) : n ≤ 2 * (trDom A a ∩ trDom A b).card := by
    have h1 := hlarge a ha
    have h2 := hlarge b hb
    have h3 := card_union_add_card_inter (trDom A a) (trDom A b)
    have h4 : (trDom A a ∪ trDom A b).card ≤ n := card_le_univ _
    omega
  have hsub : H ∩ A k ⊆ H.filter (fun a =>
      k ∈ trDom A a ∧ n ≤ 2 * (trDom A a ∩ trDom A b).card) := by
    intro a ha
    obtain ⟨haH, hak⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨haH, mem_filter.mpr ⟨mem_univ _, hak⟩, hint a haH⟩
  apply hscale
  have hrow : 4 * (K \ A k).card ≤ K.card := (mem_filter.mp hky).2
  have hdiff : (H \ A k).card ≤ (K \ A k).card :=
    card_le_card (sdiff_subset_sdiff hHK (Subset.refl _))
  have htotal := card_sdiff_add_card_inter H (A k)
  exact le_trans (show K.card ≤ 4 * (H ∩ A k).card by omega)
    (Nat.mul_le_mul_left 4 (card_le_card hsub))

end Green9
