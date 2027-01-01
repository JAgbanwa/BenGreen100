import Green9.LocalFrequency
import Green9.GraphBoxes

/-!
# Graph tests with uniform control of local frequencies
-/
namespace Green9
open Finset
noncomputable section

/-- After decomposing every test, the same step and sampled substep work
for all summands. The side length D can be chosen after the bound B on
the substep. This allows a small boundary loss when shifting the box. -/
theorem graph_frequencies (S : ℝ) (hS : 128 ≤ S)
    (J L n K N : ℕ) (hj : 1 ≤ J) (hl : 128*(2*J)^2 ≤ L) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ D : ℕ, ∃ Q : ℕ, ∀ {p : ℕ} [Fact p.Prime], Q < p →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (q : ℕ) (f : ι × Fin (16*(2*J)^2) → ZMod p → ℝ)
        (R : ι × Fin (16*(2*J)^2) → ZMod p → ZMod p → ZMod p)
        (c : ι × Fin (16*(2*J)^2) → ZMod p → ZMod p → ℂ),
        1 ≤ q ∧ q ≤ Q ∧ (∀ i x, |f i x| ≤ 1) ∧ (∀ i h k, ‖c i h k‖ ≤ 1) ∧
        LocalFrequencies R q L K B D N ε ∧
        ∀ i x, |T i x - ∑ j, graphAverage (f (i,j)) (R (i,j)) (c (i,j)) x| ≤ 1/(J:ℝ) := by
  obtain ⟨B,hB⟩ := local_frequencies _ L (n * (16*(2*J)^2)) K N (lineCost_pos S J L) hL ε he
  refine ⟨B,fun D => ?_⟩
  obtain ⟨Q,hQ⟩ := hB D
  refine ⟨Q,?_⟩
  intro p hp hlarge ι hι hn T ht
  choose U hu he' using fun i => graph_completion (ht i) hS J L hj hl
  let I := ι × Fin (16*(2*J)^2)
  have hc : Fintype.card I ≤ n * (16*(2*J)^2) := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  unfold CompletedTest at hu
  choose f R C c A hf hcoef hr hcol hag hm _hsupp hrep using fun z : I => hu z.1 z.2
  obtain ⟨q,hq,hq',hflat⟩ := hQ hlarge hc A R C hr hcol hag hm
  refine ⟨q,f,R,c,hq,hq',hf,hcoef,hflat,?_⟩
  intro i x
  have heq (j) : graphAverage (f (i,j)) (R (i,j)) (c (i,j)) = U i j := (hrep (i,j)).symm
  simp_rw [heq]
  exact he' i x

end
end Green9
