import Green9.Pad
import Green9.Extraction

/-!
# Representing a fourth cube dual by a finite list of frequency graphs

One term uses one frequency at each pair of shifts. All the terms can
be chosen with bounded coefficients. On each horizontal or vertical
slice the supported frequency points satisfy the extraction estimate.
-/
namespace Green9
noncomputable section
open scoped BigOperators
open Finset
variable {p : ℕ} [NeZero p] {S : ℝ}

/-- The real part is taken after multiplication by the complex coefficient. -/
def graphAverage (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (x : ZMod p) : ℝ :=
  𝔼 h, 𝔼 k, (f (x+h) * (f (x+k) * f (x+k+h))) *
    (c h k * ZMod.stdAddChar (x * r h k)).re

/-- Each shift pair is enumerated using the same index type. Truncation
is the only source of error. -/
theorem dual4_graphs (hS : 128 ≤ S) (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ (r : Fin (width S) → ZMod p → ZMod p → ZMod p)
      (c : Fin (width S) → ZMod p → ZMod p → ℂ),
      (∀ i h k, ‖c i h k‖ ≤ 1) ∧
      (∀ i h k, c i h k ≠ 0 →
        fineTol S / 4 ≤ ‖coeff (diff (diff f h) k) (r i h k)‖) ∧
      ∀ x, |dual p 4 f x - ∑ i, graphAverage f (r i) (c i) x| ≤ fineTol S / 4 := by
  choose r c hb he ht using
    (fun h k => padded_modes hS (diff_bound (diff_bound hf h) k))
  refine ⟨fun i h k => r h k i, fun i h k => c h k i, fun i h k => hb h k i,
    fun i h k => he h k i, ?_⟩
  intro x
  have hh := dual4_tail (show 0 < fineTol S / 4 from
    div_pos (fineTol_pos (by linarith)) (by norm_num)) hf x
  simp only [ht, Complex.re_sum, mul_sum, expect_sum_comm] at hh
  exact hh

def activeSlice (r : ZMod p → ZMod p) (c : ZMod p → ℂ) :
    Finset (ZMod p × ZMod p) :=
  univ.filter (fun z => c z.1 ≠ 0 ∧ r z.1 = z.2)

private theorem active_structured (hS : 128 ≤ S) (g : ZMod p → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (r : ZMod p → ZMod p) (c : ZMod p → ℂ)
    (he : ∀ k, c k ≠ 0 → fineTol S / 4 ≤ ‖coeff (diff g k) (r k)‖) :
    StructuredSlice (fineTol S / 4) (activeSlice r c) := by
  have hη : 0 < fineTol S / 4 := div_pos (fineTol_pos (by linarith)) (by norm_num)
  apply structured_slice g g _ hη (by linarith [fineTol_upper hS]) hg hg
  intro z hz
  obtain ⟨hn,hz'⟩ := (mem_filter.mp hz).2
  rw [← hz']
  exact he _ hn

omit [NeZero p] in
theorem diff_comm (f : ZMod p → ℝ) (h k : ZMod p) :
    diff (diff f h) k = diff (diff f k) h := by
  funext x
  simp only [diff, show x+k+h = x+h+k by abel]
  ring

theorem graph_slices (hS : 128 ≤ S) (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (r : ZMod p → ZMod p → ZMod p) (c : ZMod p → ZMod p → ℂ)
    (he : ∀ h k, c h k ≠ 0 → fineTol S / 4 ≤ ‖coeff (diff (diff f h) k) (r h k)‖) :
    (∀ h, StructuredSlice (fineTol S / 4) (activeSlice (r h) (c h))) ∧
    (∀ k, StructuredSlice (fineTol S / 4)
      (activeSlice (fun h => r h k) (fun h => c h k))) := by
  refine ⟨fun h => active_structured hS _ (diff_bound hf h) _ _ (he h), ?_⟩
  intro k
  apply active_structured hS _ (diff_bound hf k)
  intro h hh
  rw [diff_comm f k h]
  exact he h k hh

end
end Green9
