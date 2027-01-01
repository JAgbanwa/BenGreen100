import Green9.GraphFrequencies
import Green9.Empirical
import Green9.BoxAverages
import Green9.BoxMarks

/-!
# Sampling boxes on a prescribed progression

The evaluation map x may in particular enumerate a parent progression.
The mean-square sampling error is taken over both the test index and
the evaluation point. The same sample controls the total marked mass
and provides a common dilation for every retained subbox.
-/
namespace Green9
open Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι] [Nonempty ι]
  [Fintype X] [Nonempty X]

theorem sample_boxes (f : ι → ZMod p → ℝ) (R : ι → ZMod p → ZMod p → ZMod p)
    (c : ι → ZMod p → ZMod p → ℂ) (q : ZMod p) (L K B D N : ℕ) (ε : ℝ)
    (hf : ∀ i x, |f i x| ≤ 1) (hc : ∀ i h k, ‖c i h k‖ ≤ 1)
    (hL : 0 < L) (hK : 0 < K) (hD : 0 < D)
    (hfreq : LocalFrequencies R q L K B D N ε) (x : X → ZMod p) :
    ∃ (E : ι → ℕ → ℕ → Finset (ZMod p × ZMod p)) (z : Fin K → ZMod p × ZMod p)
      (s : ℕ), 1 ≤ s ∧ s ≤ B ∧
      (𝔼 j, markCost E D (z j)) ≤ 5*((Fintype.card ι : ℝ)*(894/(L:ℝ))) ∧
      (𝔼 w : ι × X, ((𝔼 j, boxMean (f w.1) (R w.1) (c w.1) q D (z j) (x w.2)) -
        graphAverage (f w.1) (R w.1) (c w.1) (x w.2))^2) ≤ 5/(K:ℝ) ∧
      ∀ i j (a b : ℕ), ∃ θ : ZMod p, ∀ t u : ℕ, t ≤ N → u ≤ N →
        a+s*t ≤ D → b+s*u ≤ D → z j ∉ E i (a+s*t) (b+s*u) →
        phaseErr (((s:ZMod p)*q) * (R i ((z j).1 + q*↑(a+s*t)) ((z j).2 + q*↑(b+s*u)) -
          θ)) ≤ ε := by
  obtain ⟨E,hE,hs⟩ := hfreq
  let F (z : ZMod p × ZMod p) (w : ι × X) :=
    boxMean (f w.1) (R w.1) (c w.1) q D z (x w.2)
  have he (w : ι × X) : (𝔼 a, F a w) = graphAverage (f w.1) (R w.1) (c w.1) (x w.2) :=
    box_mean_identity _ _ _ _ _ hD _
  have hF (a) (w : ι × X) : |F a w| ≤ 1 :=
    box_mean_bound _ _ _ _ _ (hf _) (hc _) _ _
  have hd : 0 < (Fintype.card ι : ℝ)*(894/(L:ℝ)) := by
    have := Fintype.card_pos (α := ι)
    positivity
  obtain ⟨z,hz,herr⟩ := empirical F (markCost E D) hd hF (mark_nonneg E D)
    (mark_bound E D L hL hD hE) K hK
  obtain ⟨s,h₁,h₂,h₃⟩ := hs z
  simp_rw [he] at herr
  exact ⟨E,z,s,h₁,h₂,hz,herr,h₃⟩

end Green9
