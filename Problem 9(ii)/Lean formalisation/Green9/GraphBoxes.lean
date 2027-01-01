import Green9.MixedFlattening
import Green9.GraphCompletion

/-!
# Simultaneously preparing the frequency matrices of graph tests

The pointwise decomposition and the mixed phase estimate hold for the
same summands. One positive integer controls every pair of side lengths
in the prescribed range. The step bound is uniform over all primes.
-/
namespace Green9
open Finset
noncomputable section

def FlatTest {p : ℕ} [NeZero p] (s L N : ℕ) (ε : ℝ) (T : ZMod p → ℝ) : Prop :=
  ∃ (f : ZMod p → ℝ) (R : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ),
    (∀ x, |f x| ≤ 1) ∧ (∀ h k, ‖c h k‖ ≤ 1) ∧ T = graphAverage f R c ∧
    ∀ t u : ℕ, t ≤ N → u ≤ N →
      L * (clusterBad (boxPhase R s t u) ε 0).card ≤ 884*p^2

theorem graph_boxes (S : ℝ) (hS : 128 ≤ S)
    (B L n N : ℕ) (hb : 1 ≤ B) (hl : 128*(2*B)^2 ≤ L) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ {p : ℕ} [NeZero p] {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (s : ℕ) (U : ι → Fin (16*(2*B)^2) → ZMod p → ℝ),
        1 ≤ s ∧ s ≤ Q ∧
        (∀ i j, FlatTest s L N ε (U i j)) ∧
        ∀ i x, |T i x - ∑ j, U i j x| ≤ 1/(B:ℝ) := by
  obtain ⟨Q,hQ⟩ := mixed_flattening _ L (n * (16*(2*B)^2)) N (lineCost_pos S B L) hL ε he
  refine ⟨Q,?_⟩
  intro p hp ι hι hn T ht
  choose U hu he' using fun i => graph_completion (ht i) hS B L hb hl
  let I := ι × Fin (16*(2*B)^2)
  have hc : Fintype.card I ≤ n * (16*(2*B)^2) := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  unfold CompletedTest at hu
  choose f R C c A hf hcoef hr hcol hag hm _hsupp hrep using fun z : I => hu z.1 z.2
  obtain ⟨s,hs,hs',hflat⟩ := hQ hc A R C hr hcol hag hm
  refine ⟨s,U,hs,hs',?_,he'⟩
  intro i j
  let z : I := (i,j)
  exact ⟨f z,R z,c z,hf z,hcoef z,hrep z,hflat z⟩

end
end Green9
