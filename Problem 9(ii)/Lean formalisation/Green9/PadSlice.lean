import Green9.TruncateSlice
import Green9.LineCorrelation

/-!
# Common ranks for the retained slice frequencies

Pad each truncated correlation by zero coefficients. Reordering the
padded ranks across the second shift yields a fixed number of line
averages. The normalized mean-square error does not increase.
-/

namespace Green9
noncomputable section
open Finset
open scoped BigOperators

variable {p : ℕ} [NeZero p]

def modes (η : ℝ) : ℕ := ⌈1 / η^2⌉₊

theorem pad_slice (f g : ZMod p → ℂ) (η : ℝ) (he : 0 < η)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ (r : Fin (modes η) → ZMod p) (c : Fin (modes η) → ℂ),
      (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, c i ≠ 0 → η ≤ ‖cCoeff f (r i)‖) ∧
      (𝔼 x, ‖(𝔼 y, f (x+y)*g y) - ∑ i, c i * ZMod.stdAddChar (x*r i)‖^2) ≤ η^2 := by
  let E := univ.filter fun r => η ≤ ‖cCoeff f r‖
  have hcard : Fintype.card ↥E ≤ Fintype.card (Fin (modes η)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have h : (E.card : ℝ) ≤ (modes η : ℝ) :=
      (slice_spectrum_card f η hf he).trans (Nat.le_ceil _)
    exact_mod_cast h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a (r : ZMod p) := cCoeff f r * cCoeff g (-r)
  let r : Fin (modes η) → ZMod p := Function.extend e (fun t : E => t.val) (fun _ => 0)
  let c : Fin (modes η) → ℂ := Function.extend e (fun t : E => a t.val) (fun _ => 0)
  have hr (t : E) : r (e t) = t.val := e.injective.extend_apply _ _ _
  have hc (t : E) : c (e t) = a t.val := e.injective.extend_apply _ _ _
  have hz (i : Fin (modes η)) (hi : i ∉ Set.range e) : c i = 0 :=
    Function.extend_apply' _ _ _ hi
  refine ⟨r,c,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hi
      rw [hc, show a t.val = _ from rfl, norm_mul]
      exact mul_le_one₀ (slice_coeff_bound f hf _) (norm_nonneg _) (slice_coeff_bound g hg _)
    · simp [hz i hi]
  · intro i hi
    have him : i ∈ Set.range e := by
      by_contra hn
      exact hi (hz i hn)
    obtain ⟨t,rfl⟩ := him
    rw [hr]
    exact (mem_filter.mp t.property).2
  · have hseries (x : ZMod p) : series (fun r =>
        if η ≤ ‖cCoeff f r‖ then cCoeff f r * cCoeff g (-r) else 0) x =
        ∑ i, c i * ZMod.stdAddChar (x*r i) := by
      unfold series
      simp only [ite_mul, zero_mul, ← sum_filter]
      rw [← sum_coe_sort]
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro i hi
        rw [hz i hi, zero_mul]
      · intro t
        rw [hc, hr]
    have ht := truncate_slice f g η hg
    simp only [hseries] at ht
    exact ht

private theorem mean_square_bound (G E : ZMod p → ℂ) (hG : ∀ w, ‖G w‖ ≤ 1) :
    ‖𝔼 w, G w * E w‖^2 ≤ 𝔼 w, ‖E w‖^2 := by
  have hn : ‖𝔼 w, G w * E w‖ ≤ 𝔼 w, ‖E w‖ := by
    refine (complex_expect_norm _).trans (expect_le_expect ?_)
    intro w _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hG _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1 : ℝ)) (fun w => ‖E w‖)

theorem pad_rows (f : ZMod p → ZMod p → ℂ) (G : ZMod p → ℂ)
    (g : ZMod p → ZMod p → ℂ) (η : ℝ) (he : 0 < η)
    (hf : ∀ w x, ‖f w x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (hg : ∀ w x, ‖g w x‖ ≤ 1) :
    ∃ (r : Fin (modes η) → ZMod p → ZMod p) (c : Fin (modes η) → ZMod p → ℂ),
      (∀ i w, ‖c i w‖ ≤ 1) ∧ (∀ i w, c i w ≠ 0 → η ≤ ‖cCoeff (f w) (r i w)‖) ∧
      (𝔼 x, ‖(𝔼 w, G (x+w) * (𝔼 y, f w (x+y)*g w y)) -
        ∑ i, lineMean G (c i) (r i) x‖^2) ≤ η^2 := by
  choose r c hb ha ht using fun w => pad_slice (f w) (g w) η he (hf w) (hg w)
  refine ⟨fun i w => r w i, fun i w => c w i, fun i w => hb w i, fun i w => ha w i, ?_⟩
  let E (x w : ZMod p) := (𝔼 y, f w (x+y)*g w y) -
    ∑ i, c w i * ZMod.stdAddChar (x*r w i)
  have heq (x : ZMod p) :
      (𝔼 w, G (x+w) * (𝔼 y, f w (x+y)*g w y)) -
        ∑ i, lineMean G (fun w => c w i) (fun w => r w i) x =
      𝔼 w, G (x+w) * E x w := by
    simp only [lineMean, ← expect_sum_comm, ← expect_sub_distrib, E, mul_sub, mul_sum, mul_assoc]
  simp only [heq]
  apply le_trans (b := 𝔼 x, 𝔼 w, ‖E x w‖^2)
  · exact expect_le_expect fun x _ =>
      mean_square_bound (fun w => G (x+w)) (E x) (fun _ => hG _)
  · rw [expect_comm]
    exact expect_le univ_nonempty (fun w _ => ht w)

end
end Green9
