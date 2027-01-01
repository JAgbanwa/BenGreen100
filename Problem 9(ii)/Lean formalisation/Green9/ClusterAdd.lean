import Green9.DefectIteration

namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

/-- If three functions related by addition concentrate on three phases, their
centres satisfy the same relation up to three times the concentration radius. -/
theorem cluster_add (W U V : ZMod p × ZMod p → ZMod p)
    (e : Equiv.Perm (ZMod p × ZMod p)) (d : ℝ) (a b c : ZMod p) {L : ℕ}
    (hL : 3 * 884 < L) (heq : ∀ z, W z = U z + V (e z))
    (hW : L * (univ.filter (fun z => d < phaseErr (W z - a))).card ≤ 884 * p^2)
    (hU : L * (univ.filter (fun z => d < phaseErr (U z - b))).card ≤ 884 * p^2)
    (hV : L * (univ.filter (fun z => d < phaseErr (V z - c))).card ≤ 884 * p^2) :
    phaseErr (a - (b + c)) ≤ 3 * d := by
  let A := univ.filter (fun z => d < phaseErr (W z - a))
  let B := univ.filter (fun z => d < phaseErr (U z - b))
  let C := univ.filter (fun z => d < phaseErr (V (e z) - c))
  have hC : L * C.card ≤ 884 * p^2 := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn e ?_ ?_)) hV
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · exact e.injective.injOn
  obtain ⟨z, hz⟩ : ∃ z, z ∉ A ∪ B ∪ C := by
    by_contra! h
    have hu : (univ : Finset (ZMod p × ZMod p)).card = p^2 := by
      simp [Fintype.card_prod, ZMod.card, pow_two]
    have hc : p^2 ≤ A.card + B.card + C.card := by
      rw [← hu]
      exact (card_le_card (show univ ⊆ A ∪ B ∪ C from fun z _ => h z)).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have ht := Nat.mul_lt_mul_of_pos_right hL (pow_pos (NeZero.pos p) 2)
    have hsum : L * p^2 ≤ 3 * 884 * p^2 := by
      calc
        _ ≤ L * (A.card + B.card + C.card) := Nat.mul_le_mul_left _ hc
        _ = L * A.card + L * B.card + L * C.card := by ring
        _ ≤ 884 * p^2 + 884 * p^2 + 884 * p^2 :=
          Nat.add_le_add (Nat.add_le_add hW hU) hC
        _ = _ := by ring
    exact (not_lt_of_ge hsum) ht
  simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hz
  have he : a - (b + c) = (U z - b + (V (e z) - c)) - (W z - a) := by
    rw [heq]
    abel
  rw [he]
  refine (phaseErr_sub _ _).trans ?_
  have h := (phaseErr_add _ _).trans (add_le_add hz.1.2 hz.2)
  exact (add_le_add h hz.1.1).trans (by ring_nf; exact le_rfl)

end Green9
