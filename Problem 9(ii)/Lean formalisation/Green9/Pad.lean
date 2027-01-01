import Green9.SpectralTail
import Green9.Budgets

/-!
# A common index set for the significant frequencies

Embed each truncated spectrum into a fixed finite set. Zero coefficients
fill unused positions, so no additional character contributes to the sum.
-/

namespace Green9
noncomputable section
open Finset

/-- A uniform upper bound for the size of one truncated spectrum. -/
def width (S : ℝ) : ℕ := ⌊1 / (fineTol S / 4)^2⌋₊ + 1

theorem width_upper {S : ℝ} (hS : 128 ≤ S) : (width S : ℝ) ≤ S^322 := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hη : 1 / S^152 ≤ fineTol S / 4 := by
    calc
      _ ≤ 1 / (S^151 * 4) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [show (152 : ℕ) = 151+1 by decide, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / S^151 / 4 := (div_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (fineTol_lower hS) (by norm_num)
  have hcap : 1 / (fineTol S / 4)^2 ≤ S^304 := by
    calc
      _ ≤ 1 / (1 / S^152)^2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hη 2)
      _ = _ := by
        rw [div_pow, one_pow, div_div_eq_mul_div, one_mul, div_one, ← pow_mul]
  unfold width
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ S^304 + 1 := add_le_add ((Nat.floor_le (by positivity)).trans hcap) le_rfl
    _ ≤ 2 * S^304 := by linarith only [one_le_pow₀ hs (n := 304)]
    _ ≤ S * S^304 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = S^305 := (pow_succ' S 304).symm
    _ ≤ S^322 := pow_le_pow_right₀ hs (by decide)

theorem width_size {J S : ℝ} (hJ : 128 ≤ J) (hs : J ≤ S) :
    (testBudget J : ℝ) * (width S : ℝ) ≤ S^620 := by
  have hS : 128 ≤ S := hJ.trans hs
  exact (mul_le_mul (budget_upper hJ hs) (width_upper hS) (by positivity)
    (by positivity)).trans_eq (pow_add S 298 322).symm

/-- The nonzero terms enumerate the large Fourier modes, with their
original cubic amplitudes. The conclusion also covers an empty spectrum. -/
theorem padded_modes {p : ℕ} [NeZero p] {S : ℝ} {f : ZMod p → ℝ}
    (hS : 128 ≤ S) (hf : ∀ x, |f x| ≤ 1) :
    ∃ (r : Fin (width S) → ZMod p) (c : Fin (width S) → ℂ),
      (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, c i ≠ 0 → fineTol S / 4 ≤ ‖coeff f (r i)‖) ∧
        ∀ x, partial2 f (fineTol S / 4) x =
          ∑ i, c i * ZMod.stdAddChar (x * r i) := by
  let E := spectrum f (fineTol S / 4)
  have hη : 0 < fineTol S / 4 := div_pos (fineTol_pos (by linarith)) (by norm_num)
  have hcard : Fintype.card ↥E ≤ Fintype.card (Fin (width S)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (Nat.le_floor (spectrum_card hf hη)).trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let r : Fin (width S) → ZMod p := Function.extend e (fun t : E => t.val) (fun _ => 0)
  let c : Fin (width S) → ℂ := Function.extend e (fun t : E => amplitude f t.val) (fun _ => 0)
  have hr (t : E) : r (e t) = t.val := e.injective.extend_apply _ _ _
  have hc (t : E) : c (e t) = amplitude f t.val := e.injective.extend_apply _ _ _
  have hz (i : Fin (width S)) (hi : i ∉ Set.range e) : c i = 0 :=
    Function.extend_apply' _ _ _ hi
  refine ⟨r, c, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨t, rfl⟩ := hi
      rw [hc]
      exact (single_le_sum (f := fun z => ‖amplitude f z‖)
        (fun _ _ => norm_nonneg _) (mem_univ t.val)).trans (amplitude_mass hf)
    · simp [hz i hi]
  · intro i hi
    have him : i ∈ Set.range e := by
      by_contra hn
      exact hi (hz i hn)
    obtain ⟨t, rfl⟩ := him
    rw [hr]
    exact (mem_filter.mp t.property).2
  · intro x
    unfold partial2
    rw [← sum_coe_sort]
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro i hi
      rw [hz i hi, zero_mul]
    · intro t
      rw [hc, hr]

end
end Green9
