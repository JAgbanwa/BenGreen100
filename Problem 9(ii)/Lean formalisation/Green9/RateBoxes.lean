import Green9.RateMixed
import Green9.GraphBoxes

/-! # A common explicit step bound for the completed graph tests -/
namespace Green9
open Finset
noncomputable section

theorem rate_graph_boxes (S : ℝ) (hS : 128 ≤ S)
    (B L n N : ℕ) (hb : 1 ≤ B) (hl : 128*(2*B)^2 ≤ L) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∀ {p : ℕ} [NeZero p] {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (s : ℕ) (U : ι → Fin (16*(2*B)^2) → ZMod p → ℝ),
        1 ≤ s ∧ s ≤ boxesBound S B L n N ε ∧
        (∀ i j, FlatTest s L N ε (U i j)) ∧
        ∀ i x, |T i x - ∑ j, U i j x| ≤ 1/(B:ℝ) := by
  intro p hp ι hι hn T ht
  choose U hu he' using fun i => graph_completion (ht i) hS B L hb hl
  let I := ι × Fin (16*(2*B)^2)
  have hc : Fintype.card I ≤ n * (16*(2*B)^2) := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  unfold CompletedTest at hu
  choose f R C c A hf hcoef hr hcol hag hm _hsupp hrep using fun z : I => hu z.1 z.2
  obtain ⟨s,hs,hs',hflat⟩ :=
    rate_mixed_flattening _ L (n * (16*(2*B)^2)) N (lineCost_pos S B L) hL ε he hc A R C hr hcol hag hm
  refine ⟨s,U,hs,hs',?_,he'⟩
  intro i j
  let z : I := (i,j)
  exact ⟨f z,R z,c z,hf z,hcoef z,hrep z,hflat z⟩

end
end Green9
