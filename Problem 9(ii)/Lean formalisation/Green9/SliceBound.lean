import Green9.Extraction

/-!
# Uniform size and sumset control for a slice

For small slices the permitted loss covers the entire slice. In larger
slices the threshold supplies a lower bound for every denominator in
the extraction estimate.
-/

namespace Green9
open Finset
open scoped Pointwise

noncomputable def sliceCost (η δ : ℝ) : ℝ := 2^90 / (η^70 * δ^7)

theorem select_slice {p : ℕ} [NeZero p] {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (E : Finset (ZMod p × ZMod p)) (h : StructuredSlice η E) :
    ∃ X : Finset (ZMod p × ZMod p), X ⊆ E ∧
      η^2 / 8 * ((E.card : ℝ) - δ * p / 2) ≤ X.card ∧
      ((X+X).card : ℝ) ≤ sliceCost η δ * p := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  by_cases hsmall : (E.card : ℝ) ≤ δ * p / 2
  · refine ⟨∅, empty_subset E, ?_, ?_⟩
    · rw [card_empty, Nat.cast_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsmall)
    · simp only [empty_add, card_empty, Nat.cast_zero, sliceCost]
      positivity
  have hlarge : δ * (p : ℝ) / 2 ≤ E.card := le_of_not_ge hsmall
  have hpos : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hlarge
  obtain ⟨X, hX, hsize, hdiff, hsum⟩ :=
    h E (Subset.refl E) (card_pos.mp (Nat.cast_pos.mp hpos))
  refine ⟨X, hX, ?_, ?_⟩
  · calc
      _ ≤ η^2 / 8 * (E.card : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = η^2 * (E.card : ℝ) / 8 := by ring
      _ ≤ _ := hsize
  have hsum' : ((X+X).card : ℝ) * X.card ≤ ((X-X).card : ℝ)^2 := by
    exact_mod_cast hsum
  have hlow : η^2 * (δ * (p : ℝ) / 2) / 8 ≤ X.card :=
    le_trans (by gcongr) hsize
  apply le_of_mul_le_mul_right _ (show 0 < η^70 * δ^7 * (p : ℝ)^7 by positivity)
  calc
    _ = 1024 * (((X+X).card : ℝ) * (η^2 * (δ * p / 2) / 8) *
        (η^34 * (δ * p / 2)^3)^2) := by ring
    _ ≤ 1024 * (((X+X).card : ℝ) * X.card * (η^34 * (E.card : ℝ)^3)^2) := by
      gcongr
    _ ≤ 1024 * (((X-X).card : ℝ)^2 * (η^34 * (E.card : ℝ)^3)^2) := by
      gcongr
    _ = 1024 * (((X-X).card : ℝ) * (η^34 * (E.card : ℝ)^3))^2 := by
      rw [← mul_pow]
    _ ≤ 1024 * (2^40 * (p : ℝ)^4)^2 := by gcongr
    _ = sliceCost η δ * p * (η^70 * δ^7 * (p : ℝ)^7) := by
      unfold sliceCost
      field_simp
      ring

end Green9
