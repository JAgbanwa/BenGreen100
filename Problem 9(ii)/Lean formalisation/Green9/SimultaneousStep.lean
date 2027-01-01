import Green9.DefectStep
import Green9.DefectIteration

namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

/-- Largest phase error on the given frequencies, with value zero on the empty set. -/
noncomputable def maxPhase (S : Finset (ZMod p)) (m d : ℕ) : ℝ :=
  (insert 0 S).sup' (insert_nonempty _ _) (fun a => phaseErr ((m : ZMod p)^d * a))

theorem maxPhase_nonneg (S : Finset (ZMod p)) (m d : ℕ) : 0 ≤ maxPhase S m d := by
  have h := le_sup' (fun a => phaseErr ((m : ZMod p)^d * a)) (mem_insert_self 0 S)
  simpa only [mul_zero, phaseErr_zero] using h

theorem le_maxPhase (S : Finset (ZMod p)) (m d : ℕ) {a : ZMod p} (ha : a ∈ S) :
    phaseErr ((m : ZMod p)^d * a) ≤ maxPhase S m d :=
  le_sup' (fun b => phaseErr ((m : ZMod p)^d * b)) (mem_insert_of_mem ha)

theorem maxPhase_le (S : Finset (ZMod p)) (m d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a ∈ S, phaseErr ((m : ZMod p)^d * a) ≤ δ) : maxPhase S m d ≤ δ := by
  apply sup'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | hs
  · simpa only [mul_zero, phaseErr_zero] using hδ
  · exact h a hs

/-- A common character controls every initial list. Pool the lists determined
by this character into a single set for a subsequent recurrence step. -/
theorem common_step {ι : Type} [Fintype ι] (D : ι → Finset (ZMod p))
    (W : ι → ZMod p → Finset (ZMod p)) (B C H : ℕ) (hH : 16 ≤ H)
    (hD : ∀ i, (D i).card ≤ B) (hW : ∀ i q, (W i q).card ≤ C) :
    ∃ (q : ℕ) (S : Finset (ZMod p)), 1 ≤ q ∧ q ≤ H^(Fintype.card ι * B) ∧
      S.card ≤ Fintype.card ι * C ∧
      (∀ i a, a ∈ D i → phaseErr ((q : ZMod p) * a) ≤ 32 / (H : ℝ)) ∧
      ∀ i, W i q ⊆ S := by
  have bound (T : ι → Finset (ZMod p)) (M : ℕ) (h : ∀ i, (T i).card ≤ M) :
      (univ.biUnion T).card ≤ Fintype.card ι * M := by
    calc
      _ ≤ ∑ i, (T i).card := card_biUnion_le
      _ ≤ ∑ _i : ι, M := sum_le_sum fun i _ => h i
      _ = _ := by simp
  obtain ⟨q, hq, hu, he⟩ := character_step (univ.biUnion D) hH
  refine ⟨q, univ.biUnion (fun i => W i q), hq,
    hu.trans (Nat.pow_le_pow_right (by omega) (bound D B hD)),
    bound _ C (fun i => hW i q), ?_, ?_⟩
  · exact fun i a ha => he a (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩)
  · exact fun i _ ha => mem_biUnion.mpr ⟨i, mem_univ _, ha⟩

end Green9
