import Green9.Basic

/-!
# Greedy decomposition with a cardinality budget

The pointwise indicator identity records exact coverage and disjointness
together. Empty pieces pad the list if the stopping threshold is reached
before the budget is exhausted.
-/

namespace Green9
open Finset

/-- Repeatedly remove a good piece of size at least b until at most d
points remain. At most M pieces are required if the initial size is at
most M times b. -/
theorem greedy_pieces {α : Type} [DecidableEq α] (D : Finset α)
    (Good : Finset α → Prop) (h0 : Good ∅) (b d : ℝ) (hd : 0 ≤ d)
    (M : ℕ) (hM : (D.card : ℝ) ≤ M * b)
    (hstep : ∀ E ⊆ D, d < (E.card : ℝ) → ∃ U ⊆ E, Good U ∧ b ≤ (U.card : ℝ)) :
    ∃ (V : Fin M → Finset α) (R : Finset α),
      (∀ i, Good (V i)) ∧ (R.card : ℝ) ≤ d ∧
        ∀ x, (if x ∈ D then (1:ℝ) else 0) = (if x ∈ R then (1:ℝ) else 0) +
          ∑ i, if x ∈ V i then (1:ℝ) else 0 := by
  induction M generalizing D with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hM
    exact ⟨fun _ => ∅, D, fun _ => h0, hM.trans hd, fun x => by simp⟩
  | succ M ih =>
    by_cases hstop : (D.card : ℝ) ≤ d
    · exact ⟨fun _ => ∅, D, fun _ => h0, hstop, fun x => by simp⟩
    obtain ⟨U, hU, hgood, hsize⟩ := hstep D (Subset.refl _) (lt_of_not_ge hstop)
    have hrem : ((D \ U).card : ℝ) ≤ M * b := by
      rw [card_sdiff hU, Nat.cast_sub (card_le_card hU)]
      rw [Nat.cast_succ] at hM
      linarith
    obtain ⟨V, R, hV, hR, hcover⟩ := ih (D \ U) hrem
      (fun E hE => hstep E (hE.trans sdiff_subset))
    refine ⟨Fin.cons U V, R, ?_, hR, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hgood
      · simpa only [Fin.cons_succ] using hV j
    · intro x
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [add_left_comm, ← hcover x]
      by_cases hx : x ∈ U
      · simp [hx, hU hx]
      · simp [hx]

end Green9
