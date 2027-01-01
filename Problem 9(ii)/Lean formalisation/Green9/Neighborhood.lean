import Green9.Basic

/-!
# A large neighborhood with few bad pairs

Count edges and common neighbors in both orders. If every neighborhood
of size at least β|E|/2 had too many bad pairs, their total number would
exceed the upper bound from the common-neighbor threshold.
-/

namespace Green9
open Finset

section Counting

variable {G : Type} [AddCommGroup G] [DecidableEq G] (E S : Finset G)

private def nbr (a : G) : Finset G := E.filter fun x => x - a ∈ S

private def common (z : G × G) : Finset G :=
  E.filter fun a => z.1 - a ∈ S ∧ z.2 - a ∈ S

private lemma sum_neighbors :
    (∑ a ∈ E, ((nbr E S a).card : ℝ)) =
      (((E ×ˢ E).filter fun z => z.1 - z.2 ∈ S).card : ℝ) := by
  unfold nbr
  simp only [← sum_boole]
  rw [sum_product, sum_comm]

private lemma sum_pairs (bad : G × G → Prop) [DecidablePred bad] :
    (∑ a ∈ E, (((nbr E S a ×ˢ nbr E S a).filter bad).card : ℝ)) =
      ∑ z ∈ (E ×ˢ E).filter bad, ((common E S z).card : ℝ) := by
  have he (a : G) : (nbr E S a ×ˢ nbr E S a).filter bad =
      ((E ×ˢ E).filter bad).filter (fun z => z.1 - a ∈ S ∧ z.2 - a ∈ S) := by
    ext z
    simp only [nbr, mem_filter, mem_product]
    tauto
  simp_rw [he]
  unfold common
  simp only [← sum_boole]
  rw [sum_comm]

private lemma pair_bound {β : ℝ} (hb : 0 < β) :
    (∑ a ∈ E, ((((nbr E S a ×ˢ nbr E S a).filter
        fun z => ((common E S z).card : ℝ) < β^4 / 1000 * (E.card : ℝ))).card : ℝ))
      ≤ β^4 / 1000 * (E.card : ℝ)^3 := by
  let bad (z : G × G) := ((common E S z).card : ℝ) < β^4 / 1000 * (E.card : ℝ)
  let B := (E ×ˢ E).filter bad
  rw [sum_pairs]
  have hcard : (B.card : ℝ) ≤ (E.card : ℝ)^2 := by
    rw [sq, ← Nat.cast_mul, ← card_product]
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  calc
    _ ≤ ∑ _z ∈ B, β^4 / 1000 * (E.card : ℝ) := by
      apply sum_le_sum
      intro z hz
      exact (show ((common E S z).card : ℝ) < β^4 / 1000 * (E.card : ℝ)
        from (mem_filter.mp hz).2).le
    _ = (B.card : ℝ) * (β^4 / 1000 * (E.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (E.card : ℝ)^2 * (β^4 / 1000 * (E.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Counting

/-- The arithmetic part of the averaging argument. -/
private lemma dense_index {G : Type} (E : Finset G) (u b : G → ℝ)
    (β : ℝ) (hb : 0 < β) (hb1 : β ≤ 1) (hne : E.Nonempty)
    (hbpos : ∀ a ∈ E, 0 ≤ b a)
    (hedge : β * (E.card : ℝ)^2 ≤ ∑ a ∈ E, u a)
    (hbad : (∑ a ∈ E, b a) ≤ β^4 / 1000 * (E.card : ℝ)^3) :
    ∃ a ∈ E, β * (E.card : ℝ) / 2 ≤ u a ∧ b a ≤ (u a)^2 / 16 := by
  let n := (E.card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hne)
  by_contra! hfail
  have point (a : G) (ha : a ∈ E) :
      β * n * u a ≤ β^2 * n^2 / 2 + 32 * b a := by
    rcases lt_or_ge (u a) (β*n/2) with h | h
    · have hsmall := mul_le_mul_of_nonneg_left h.le (mul_pos hb hn).le
      linarith only [hsmall, hbpos a ha]
    · have hlarge := hfail a ha h
      have hu := (show 0 < β * n / 2 by positivity).le.trans h
      have hmul := mul_le_mul_of_nonneg_right h hu
      linarith only [hlarge, hmul, show 0 ≤ β^2 * n^2 by positivity]
  have estimate : β^2 * n^3 ≤ β^2 * n^3 / 2 + 32 * (β^4 / 1000 * n^3) := by
    calc
      _ = β * n * (β * n^2) := by ring
      _ ≤ β * n * ∑ a ∈ E, u a := mul_le_mul_of_nonneg_left hedge (mul_pos hb hn).le
      _ = ∑ a ∈ E, β * n * u a := mul_sum _ _ _
      _ ≤ ∑ a ∈ E, (β^2 * n^2 / 2 + 32 * b a) := sum_le_sum point
      _ = β^2 * n^3 / 2 + 32 * ∑ a ∈ E, b a := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        unfold n
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad (by norm_num))
  have hpow : β^4 ≤ β^2 := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hb.le hb1)
  have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ n^3 by positivity)
  have hpos : 0 < β^2 * n^3 := by positivity
  linarith only [estimate, hmul, hpos]

/-- A dense difference graph contains a large neighborhood in which at
most a sixteenth of the ordered pairs have too few common neighbors. -/
theorem dense_neighborhood {G : Type} [AddCommGroup G] [DecidableEq G]
    (E S : Finset G) (β : ℝ) (hb : 0 < β) (hb1 : β ≤ 1) (hne : E.Nonempty)
    (hedge : β * (E.card : ℝ)^2 ≤ (((E ×ˢ E).filter fun z => z.1 - z.2 ∈ S).card : ℝ)) :
    ∃ U : Finset G, U ⊆ E ∧ β * (E.card : ℝ) / 2 ≤ U.card ∧
      (((U ×ˢ U).filter fun z =>
        ((E.filter fun a => z.1 - a ∈ S ∧ z.2 - a ∈ S).card : ℝ)
          < β^4 / 1000 * (E.card : ℝ)).card : ℝ) ≤ (U.card : ℝ)^2 / 16 := by
  let u (a : G) := ((nbr E S a).card : ℝ)
  let b (a : G) := (((nbr E S a ×ˢ nbr E S a).filter fun z =>
    ((common E S z).card : ℝ) < β^4 / 1000 * (E.card : ℝ)).card : ℝ)
  have hsum : β * (E.card : ℝ)^2 ≤ ∑ a ∈ E, u a :=
    hedge.trans_eq (sum_neighbors E S).symm
  obtain ⟨a, _, hu, hsmall⟩ :=
    dense_index E u b β hb hb1 hne (fun _ _ => Nat.cast_nonneg _) hsum (pair_bound E S hb)
  exact ⟨nbr E S a, filter_subset _ _, hu, hsmall⟩

end Green9
