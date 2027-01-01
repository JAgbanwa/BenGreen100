import Green9.Templates
import Green9.Subdivision
import Green9.Phase

/-!
# A common multiplier for graph defects

All vertical differences of two graph sums with the same first coordinate
lie in the zero fibre of the fourfold graph. The size of this fibre controls
the number of coordinates in simultaneous Dirichlet approximation.
-/

namespace Green9
open Finset

/-- Simultaneous approximation of a finite set of cyclic frequencies. -/
theorem character_step {p H : ℕ} [NeZero p] (S : Finset (ZMod p)) (hH : 16 ≤ H) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ H^S.card ∧
      ∀ a ∈ S, ‖ZMod.stdAddChar ((q : ZMod p) * a) - 1‖ ≤ 32 / (H : ℝ) := by
  let e := Fintype.equivFin ↥S
  have hpos : 0 < H := by omega
  obtain ⟨q, hq, hu, hfreq⟩ :=
    simultaneousDirichlet (fun j => (e.symm j).val.val) (NeZero.pos p) hpos
  refine ⟨q, hq, by simpa using hu, ?_⟩
  intro a ha
  obtain ⟨z, hz⟩ := hfreq (e ⟨a, ha⟩)
  rw [e.symm_apply_apply] at hz
  have h := phase_variation (p := p) (L := 1) (x := q) (y := 0) (r := a.val)
    hpos (by simpa using hH) ⟨z, by
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, mul_one]
      exact hz.trans (by omega)⟩
  simpa using h

/-- The multiplier applies to all zero fibres at once and also to any
additional list of constants. -/
theorem four_fiber_step {p m M H : ℕ} [NeZero p] (f : Fin m → ZMod p → ZMod p)
    (h : ∀ i, (graphFourfold (f i)).card ≤ M*p)
    (S : Finset (ZMod p)) (hH : 16 ≤ H) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ H^(m*M^2 + S.card) ∧
      (∀ a ∈ S, ‖ZMod.stdAddChar ((q : ZMod p) * a) - 1‖ ≤ 32 / (H : ℝ)) ∧
      ∀ i a, a ∈ fourFiber (f i) 0 →
        ‖ZMod.stdAddChar ((q : ZMod p) * a) - 1‖ ≤ 32 / (H : ℝ) := by
  let D := univ.biUnion (fun i => fourFiber (f i) 0)
  have hd : D.card ≤ m*M^2 := by
    calc
      D.card ≤ ∑ i, (fourFiber (f i) 0).card := card_biUnion_le
      _ ≤ ∑ _i : Fin m, M^2 := by
        apply sum_le_sum
        intro i _
        exact four_fiber_bound (f i) (M := M) (by simpa [ZMod.card] using h i) 0
      _ = m*M^2 := by simp
  have hu : (D ∪ S).card ≤ m*M^2 + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right hd _)
  obtain ⟨q, hq, hb, hv⟩ := character_step (D ∪ S) hH
  refine ⟨q, hq, hb.trans (Nat.pow_le_pow_right (by omega) hu), ?_, ?_⟩
  · exact fun a ha => hv a (mem_union_right _ ha)
  · intro i a ha
    exact hv a (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩))

/-- The Cauchy defects of each centred graph and the prescribed constants
are small in the same character. -/
theorem defect_step {p m M H : ℕ} [NeZero p] (f : Fin m → ZMod p → ZMod p)
    (h : ∀ i, (graphFourfold (f i)).card ≤ M*p)
    (S : Finset (ZMod p)) (hH : 16 ≤ H) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ H^(m*M^2 + S.card) ∧
      (∀ a ∈ S, ‖ZMod.stdAddChar ((q : ZMod p) * a) - 1‖ ≤ 32 / (H : ℝ)) ∧
      ∀ i a b, ‖ZMod.stdAddChar ((q : ZMod p) *
        (f i (a+b) + f i 0 - (f i a + f i b))) - 1‖ ≤ 32 / (H : ℝ) := by
  obtain ⟨q, hq, hu, hs, hd⟩ := four_fiber_step f h S hH
  refine ⟨q, hq, hu, hs, ?_⟩
  intro i a b
  exact hd i _ ((mem_fourFiber _ _ _).mpr ⟨a+b, 0, a, b, by simp, rfl⟩)

end Green9
