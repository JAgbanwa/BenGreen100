import Green9.GraphReduction

/-!
# Replacing frequencies on pieces of a graph

The frequency map may be extended separately on each piece. Only its
values where the corresponding coefficient is active contribute to
the average. The omitted pairs cost at most their ambient density.
-/

namespace Green9
open Finset
open scoped BigOperators

variable {p m : ℕ} [NeZero p]

omit [NeZero p] in
private lemma partition_subset (E V : Finset (ZMod p × ZMod p))
    (U : Fin m → Finset (ZMod p × ZMod p))
    (he : ∀ z, (if z ∈ V then (1 : ℝ) else 0) =
      (if z ∈ E then (1 : ℝ) else 0) + ∑ i, if z ∈ U i then (1 : ℝ) else 0)
    (i : Fin m) : U i ⊆ V := by
  intro z hz
  have hn (j : Fin m) : 0 ≤ (if z ∈ U j then (1 : ℝ) else 0) := by
    split <;> norm_num
  have hsum := single_le_sum (s := univ) (fun j _ => hn j) (mem_univ i)
  rw [if_pos hz] at hsum
  by_contra hv
  have h := he z
  rw [if_neg hv] at h
  split at h <;> linarith

private lemma graphAverage_congr (f : ZMod p → ℝ)
    (r s : ZMod p → ZMod p → ZMod p) (c : ZMod p → ZMod p → ℂ)
    (U : Finset (ZMod p × ZMod p))
    (hs : ∀ h k, (h,k) ∈ U → s h k = r h k) (x : ZMod p) :
    graphAverage f s (mask c U) x = graphAverage f r (mask c U) x := by
  unfold graphAverage
  refine expect_congr rfl fun h _ => expect_congr rfl fun k _ => ?_
  by_cases hu : (h,k) ∈ U
  · rw [hs h k hu]
  · simp [mask, hu]

/-- Completing each frequency map off its assigned piece leaves the
corresponding graph term unchanged. The only error is the remainder. -/
theorem completed_average {p m : ℕ} [NeZero p]
    (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (E V : Finset (ZMod p × ZMod p)) (U : Fin m → Finset (ZMod p × ZMod p))
    (r' : Fin m → ZMod p → ZMod p → ZMod p)
    (he : ∀ z, (if z ∈ V then (1 : ℝ) else 0) =
      (if z ∈ E then (1 : ℝ) else 0) + ∑ i, if z ∈ U i then (1 : ℝ) else 0)
    (hr : ∀ i h k, (h,k) ∈ U i → r' i h k = r h k) :
    ∀ x, |graphAverage f r (mask c V) x -
      ∑ i, graphAverage f (r' i) (mask c (U i)) x| ≤ (E.card : ℝ) / (p : ℝ)^2 := by
  have hsub := partition_subset E V U he
  have hbound (h k) : ‖mask c V h k‖ ≤ 1 := by
    unfold mask
    split
    · exact hc h k
    · norm_num
  have hpart (z : ZMod p × ZMod p) :
      (if z ∈ active (mask c V) then (1 : ℝ) else 0) =
      (if z ∈ E ∩ active c then (1 : ℝ) else 0) +
        ∑ i, if z ∈ U i ∩ active c then (1 : ℝ) else 0 := by
    by_cases hz : c z.1 z.2 = 0
    · simp [active, mask, hz]
    · by_cases hv : z ∈ V <;> simpa [active, mask, hz, hv] using he z
  have hmask (i) : mask (mask c V) (U i ∩ active c) = mask c (U i) := by
    funext h k
    by_cases hu : (h,k) ∈ U i
    · by_cases hz : c h k = 0 <;> simp [mask, active, hu, hz, hsub i hu]
    · simp [mask, hu]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have herr : ((E ∩ active c).card : ℝ) ≤ (E.card : ℝ) / (p : ℝ)^2 * (p : ℝ)^2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hp)]
    exact Nat.cast_le.mpr (card_le_card inter_subset_left)
  intro x
  have h := masked_error f r (mask c V) hf hbound (fun i => U i ∩ active c)
    (E ∩ active c) herr hpart x
  simp only [hmask] at h
  simp only [fun i => graphAverage_congr f r (r' i) c (U i) (hr i) x]
  exact h

end Green9
