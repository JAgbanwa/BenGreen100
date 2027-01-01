import Green9.Basic

/-!
# Greedy covering by shifts

Averaging over the possible new shifts finds one that meets at least
a fraction 1/d of the remaining sets. The resulting bound is stated
using natural numbers, so it also applies to an empty family.
-/

namespace Green9
open Finset

/-- Translation preserves the number of admissible choices of a shift. -/
theorem shifted_card {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (h : G) :
    (Finset.univ.filter (fun t => h+t ∈ A)).card = A.card := by
  refine card_bij (fun t _ => h + t) ?_ ?_ ?_
  · exact fun _ ht => (mem_filter.mp ht).2
  · exact fun _ _ _ _ he => add_left_cancel he
  · intro a ha
    have he : h + (a - h) = a := by abel
    exact ⟨a - h, mem_filter.mpr ⟨mem_univ _, he.symm ▸ ha⟩, he⟩

private theorem hit_many {G I : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (A : I → Finset G) (R : Finset I) (d : ℕ)
    (hA : ∀ i ∈ R, Fintype.card G ≤ d * (A i).card) :
    ∃ t : G, R.card ≤ d * (R.filter (fun i => t ∈ A i)).card := by
  let hits (t : G) := (R.filter (fun i => t ∈ A i)).card
  have count : ∑ t : G, hits t = ∑ i ∈ R, (A i).card := by
    calc
      _ = ∑ t : G, ∑ i ∈ R, if t ∈ A i then (1 : ℕ) else 0 := by
        simp [hits]
      _ = _ := by
        rw [sum_comm]
        simp
  obtain ⟨t, _, hmax⟩ := exists_max_image univ hits univ_nonempty
  refine ⟨t, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := G))⟩
  calc
    Fintype.card G * R.card = ∑ _i ∈ R, Fintype.card G := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ R, d * (A i).card := sum_le_sum hA
    _ = d * ∑ s : G, hits s := by rw [count, mul_sum]
    _ ≤ d * ∑ _s : G, hits t := Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = Fintype.card G * (d * hits t) := by
      rw [sum_const, smul_eq_mul, card_univ]
      ring

/-- For dense sets indexed by D, some m shifts miss at most a fraction
d/(m+d) of the indices. Repeated choices are counted only once. -/
theorem shift_cover {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [DecidableEq I] (A : I → Finset G) (D : Finset I) (d : ℕ) (hd : 1 ≤ d)
    (hA : ∀ i ∈ D, Fintype.card G ≤ d * (A i).card) (m : ℕ) :
    ∃ T : Finset G, T.card ≤ m ∧
      (m+d) * (D.filter (fun i => Disjoint T (A i))).card ≤ d * D.card := by
  induction m with
  | zero =>
    exact ⟨∅, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨T, ht, hmiss⟩ := ih
    let R := D.filter (fun i => Disjoint T (A i))
    obtain ⟨t, hhit⟩ := hit_many A R d (fun i hi => hA i (mem_filter.mp hi).1)
    let H := R.filter (fun i => t ∈ A i)
    let Q := R.filter (fun i => t ∉ A i)
    have hsplit : H.card + Q.card = R.card :=
      filter_card_add_filter_neg_card_eq_card (s := R) (fun i => t ∈ A i)
    have hrem : D.filter (fun i => Disjoint (insert t T) (A i)) = Q := by
      ext i
      simp only [Q, R, mem_filter, disjoint_insert_left]
      tauto
    have hq : Q.card ≤ (m+d) * H.card := by
      have hbetter : Q.card ≤ (d-1) * H.card := by
        have hprod : H.card + (d-1) * H.card = d * H.card := by
          rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
        have hl : H.card + Q.card ≤ H.card + (d-1) * H.card := by
          rw [hsplit, hprod]
          exact hhit
        exact Nat.le_of_add_le_add_left hl
      exact hbetter.trans (Nat.mul_le_mul_right _ (by omega))
    refine ⟨insert t T, (card_insert_le t T).trans (Nat.add_le_add_right ht 1), ?_⟩
    rw [hrem]
    calc
      _ = (m+d) * Q.card + Q.card := by ring
      _ ≤ (m+d) * Q.card + (m+d) * H.card := Nat.add_le_add_left hq _
      _ = (m+d) * R.card := by rw [← Nat.mul_add, Nat.add_comm Q.card, hsplit]
      _ ≤ d * D.card := hmiss

end Green9
