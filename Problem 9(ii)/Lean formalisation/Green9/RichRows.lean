import Green9.Basic

namespace Green9
open Finset

private theorem filter_count {G : Type} (s : Finset G) (f : G → Prop) [DecidablePred f] :
    (s.filter f).card = ∑ x ∈ s, if f x then 1 else 0 := by
  simp only [sum_boole, Nat.cast_id]

/-- At each column take its incident rows and remove those with many partners
having too few common neighbours. Averaging the surviving sets gives a rich set. -/
theorem rich_rows {G : Type} [DecidableEq G] [Fintype G] [Nonempty G]
    (A : G → Finset G) (D B : ℕ) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hden : (Fintype.card G)^2 ≤ D * ∑ h, (A h).card) :
    ∃ H : Finset G, H ⊆ Finset.univ ∧ Fintype.card G ≤ 4*D*H.card ∧
      (∀ a ∈ H, (A a).Nonempty) ∧ ∀ b ∈ H,
      B * (H.filter (fun a => 16*D^2*B * (A a ∩ A b).card < Fintype.card G)).card ≤
        Fintype.card G := by
  let n := Fintype.card G
  let U (z : G) := univ.filter (fun a => z ∈ A a)
  let bad (b a : G) : Prop := 16 * D^2 * B * (A a ∩ A b).card < n
  let E (z b : G) := ((U z).filter (bad b)).card
  let W (z : G) := (U z).filter (fun b => n < B * E z b)
  let H (z : G) := U z \ W z
  have hsum : ∑ z, (U z).card = ∑ a, (A a).card := by
    simp only [U, filter_count]
    rw [sum_comm]
    simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
  have hswap : ∑ z, ∑ b ∈ U z, E z b = ∑ b, ∑ z ∈ A b, E z b := by
    simp only [U, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  -- Each ordered bad pair occurs in fewer than n/(16 D² B) columns.
  have hpair (b : G) : 16 * D^2 * B * (∑ z ∈ A b, E z b) ≤ n * n := by
    have hc : ∑ z ∈ A b, E z b = ∑ a, if bad b a then (A a ∩ A b).card else 0 := by
      simp only [E, U, filter_filter, filter_count]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      by_cases h : bad b a
      · simp only [h, and_true, if_true, sum_boole, Nat.cast_id, filter_mem_eq_inter,
          inter_comm (A b) (A a)]
      · simp [h]
    rw [hc, mul_sum]
    calc
      _ ≤ ∑ _a : G, n := by
        apply sum_le_sum
        intro a _
        by_cases h : bad b a
        · rw [if_pos h]
          exact h.le
        · simp [h]
      _ = _ := by simp [n]
  have hdrop (z : G) : n * (W z).card ≤ B * ∑ b ∈ U z, E z b := by
    calc
      _ = ∑ _b ∈ W z, n := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ W z, B * E z b :=
        sum_le_sum fun b hb => (mem_filter.mp hb).2.le
      _ ≤ ∑ b ∈ U z, B * E z b :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => mul_nonneg ((Nat.zero_le 1).trans hB) (Nat.zero_le _))
      _ = _ := (mul_sum _ _ _).symm
  have htotal : 16 * D^2 * (∑ z, (W z).card) ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos : 0 < n)
    calc
      _ = 16 * D^2 * ∑ z, n * (W z).card := by rw [← mul_sum]; ring
      _ ≤ 16 * D^2 * ∑ z, B * ∑ b ∈ U z, E z b :=
        Nat.mul_le_mul_left _ (sum_le_sum fun z _ => hdrop z)
      _ = 16 * D^2 * B * ∑ b, ∑ z ∈ A b, E z b := by rw [← mul_sum, ← mul_assoc, hswap]
      _ ≤ ∑ _b : G, n * n := by rw [mul_sum]; exact sum_le_sum fun b _ => hpair b
      _ = _ := by simp [n, pow_two]
  have hsplit : (∑ z, (H z).card) + (∑ z, (W z).card) = ∑ z, (U z).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => card_sdiff_add_card_eq_card (filter_subset _ _)
  have hsumH : n * n ≤ ∑ z, 4 * D * (H z).card := by
    rw [← mul_sum]
    change n^2 ≤ D * ∑ a, (A a).card at hden
    rw [← hsum, ← hsplit, Nat.mul_add] at hden
    have hW : 4 * D * (∑ z, (W z).card) ≤ n^2 :=
      (Nat.mul_le_mul_right _ (by nlinarith : 4 * D ≤ 16 * D^2)).trans htotal
    nlinarith only [hden, hW]
  obtain ⟨z, hz⟩ : ∃ z, n ≤ 4 * D * (H z).card := by
    by_contra! h
    have hh : ∑ z, 4 * D * (H z).card < ∑ _z : G, n :=
      sum_lt_sum_of_nonempty univ_nonempty fun z _ => h z
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at hh
    exact (not_lt_of_ge hsumH) hh
  refine ⟨H z, subset_univ _, hz, ?_, ?_⟩
  · intro a ha
    exact ⟨z, (mem_filter.mp (mem_sdiff.mp ha).1).2⟩
  · intro b hb
    have hh : B * E z b ≤ n := le_of_not_gt fun h =>
      (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
    exact (Nat.mul_le_mul_left B (card_le_card
      (filter_subset_filter (bad b) sdiff_subset))).trans hh

end Green9
