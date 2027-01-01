import Green9.RateBoxes
import Green9.RateLines
import Green9.LocalFrequency

/-!
# Explicit bounds for local frequencies

The sample-dependent step uses the line estimate. Its worst-case size
fixes the tolerance in the mixed estimate before choosing the sample.
-/
namespace Green9
open Finset
noncomputable section

set_option maxHeartbeats 650000 in
theorem rate_local_frequencies (M L n K N : ℕ) (hM : 0 < M) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∀ D : ℕ, ∀ {p : ℕ} [Fact p.Prime],
      mixedBound M L n D (share (ε/3) (lineBound M (n*(K*2)) N (ε/3))) < p →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ (A : ι → ZMod p → Finset (ZMod p)) (R C : ι → ZMod p → ZMod p → ZMod p),
      (∀ i, Lines M (R i)) → (∀ i, Lines M (C i)) →
      (∀ i, AgreeOn (A i) (R i) (C i)) →
      (∀ i, L * (∑ h, (univ \ A i h).card) ≤ 10*p^2) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ mixedBound M L n D
        (share (ε/3) (lineBound M (n*(K*2)) N (ε/3))) ∧
        LocalFrequencies R q L K (lineBound M (n*(K*2)) N (ε/3)) D N ε := by
  let B := lineBound M (n*(K*2)) N (ε/3)
  let δ := share (ε/3) B
  obtain ⟨hδ,hd⟩ := share_spec (by positivity : 0 < ε/3) (Nat.cast_nonneg B)
  intro D p hp hlarge ι hι hn A R C hR hC hag hm
  obtain ⟨q,hq,hq',hf⟩ := rate_mixed_flattening M L n D hM hL δ hδ hn A R C hR hC hag hm
  have hq₀ : (q:ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hq'.trans_lt hlarge), ZMod.val_zero] at this
    omega
  refine ⟨q,hq,hq',fun i t u => boundaryBad (R i) (C i) q t u δ,
    fun i t u ht hu => boundary_bad (A i) (R i) (C i) q t u L δ (hag i) (hm i) (hf i t u ht hu),?_⟩
  intro z
  let I := ι × Fin K × Bool
  have hsize : Fintype.card I ≤ n*(K*2) := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ hn
  let f (i : I) := edge (R i.1) (C i.1) q (z i.2.1) i.2.2
  have hline (i) : (graphFourfold (f i)).card ≤ M*p := by
    obtain ⟨a,j,b⟩ := i
    obtain ⟨h₁,h₂⟩ := boundary_control (R a) (C a) (hR a) (hC a) (z j).1 (z j).2 _ hq₀
    cases b
    · exact h₁
    · exact h₂
  obtain ⟨s,hs,hs',hv⟩ :=
    rate_line_flattening M (n*(K*2)) N (ε/3) (by positivity) hsize f hline
  have he' : (s:ℝ)*δ ≤ ε/3 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs' : (s:ℝ) ≤ B) hδ.le).trans hd
  refine ⟨s,hs,hs',?_⟩
  intro i j a b
  refine ⟨centre (R i) (C i) q (z j) a b,?_⟩
  intro t u ht hu _ _ hz
  exact edge_variation (R i) (C i) q (z j) s N ε δ he' (fun b => hv (i,j,b)) a b t u ht hu hz

/-- After decomposing every test, the same step and sampled substep work
for all summands. The side length D can be chosen after the bound B on
the substep. This allows a small boundary loss when shifting the box. -/
theorem rate_graph_frequencies (S : ℝ) (hS : 128 ≤ S)
    (J L n K N : ℕ) (hj : 1 ≤ J) (hl : 128*(2*J)^2 ≤ L) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∀ D : ℕ, ∀ {p : ℕ} [Fact p.Prime], innerBound S J L n K N ε D < p →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (q : ℕ) (f : ι × Fin (16*(2*J)^2) → ZMod p → ℝ)
        (R : ι × Fin (16*(2*J)^2) → ZMod p → ZMod p → ZMod p)
        (c : ι × Fin (16*(2*J)^2) → ZMod p → ZMod p → ℂ),
        1 ≤ q ∧ q ≤ innerBound S J L n K N ε D ∧ (∀ i x, |f i x| ≤ 1) ∧ (∀ i h k, ‖c i h k‖ ≤ 1) ∧
        LocalFrequencies R q L K (outerBound S J L n K N ε) D N ε ∧
        ∀ i x, |T i x - ∑ j, graphAverage (f (i,j)) (R (i,j)) (c (i,j)) x| ≤ 1/(J:ℝ) := by
  intro D p hp hlarge ι hι hn T ht
  choose U hu he' using fun i => graph_completion (ht i) hS J L hj hl
  let I := ι × Fin (16*(2*J)^2)
  have hc : Fintype.card I ≤ n * (16*(2*J)^2) := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  unfold CompletedTest at hu
  choose f R C c A hf hcoef hr hcol hag hm _hsupp hrep using fun z : I => hu z.1 z.2
  obtain ⟨q,hq,hq',hflat⟩ :=
    rate_local_frequencies _ L (n * (16*(2*J)^2)) K N (lineCost_pos S J L) hL ε he D
      hlarge hc A R C hr hcol hag hm
  refine ⟨q,f,R,c,hq,hq',hf,hcoef,hflat,?_⟩
  intro i x
  have heq (j) : graphAverage (f (i,j)) (R (i,j)) (c (i,j)) = U i j := (hrep (i,j)).symm
  simp_rw [heq]
  exact he' i x

end
end Green9
