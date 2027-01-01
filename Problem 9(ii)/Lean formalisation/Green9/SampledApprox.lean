import Green9.BoxApprox

/-!
# Approximation on translated progressions

The empirical estimate is on any prescribed finite family of points.
The second estimate is pointwise on every progression of step s*q.
The sampled means serve as a common intermediate function.
-/
namespace Green9
open Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι] [Nonempty ι]
  [Fintype X] [Nonempty X]

theorem sampled_approx (f : ι → ZMod p → ℝ) (R : ι → ZMod p → ZMod p → ZMod p)
    (c : ι → ZMod p → ZMod p → ℂ) (q : ZMod p) (L K B D N : ℕ) (ε : ℝ)
    (hf : ∀ i x, |f i x| ≤ 1) (hc : ∀ i h k, ‖c i h k‖ ≤ 1)
    (hL : 0 < L) (hK : 0 < K) (hD : 0 < D) (hN : 0 < N) (he : 0 ≤ ε)
    (hfreq : LocalFrequencies R q L K B D N ε) (x : X → ZMod p) :
    ∃ (E : ι → ℕ → ℕ → Finset (ZMod p × ZMod p)) (z : Fin K → ZMod p × ZMod p)
      (s : ℕ) (θ : ι → Fin K → ℕ → ℕ → ZMod p), 1 ≤ s ∧ s ≤ B ∧
      (𝔼 w : ι × X, ((𝔼 j, boxMean (f w.1) (R w.1) (c w.1) q D (z j) (x w.2)) -
        graphAverage (f w.1) (R w.1) (c w.1) (x w.2))^2) ≤ 5/(K:ℝ) ∧
      ∀ i y (t : ℕ),
        |(𝔼 j, boxMean (f i) (R i) (c i) q D (z j) (y+(s:ZMod p)*q*t)) -
         (𝔼 j, frozenBox (f i) (R i) (c i) q D s N (z j) (E i) (θ i j) y t)| ≤
        6*B*(N:ℝ)/D + t*ε + 5*((Fintype.card ι : ℝ)*(894/(L:ℝ))) := by
  obtain ⟨E,z,s,hs,hs',hz,herr,h⟩ := sample_boxes f R c q L K B D N ε hf hc hL hK hD hfreq x
  choose θ hθ using h
  letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  refine ⟨E,z,s,θ,hs,hs',herr,?_⟩
  intro i y t
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply le_trans (b := 𝔼 j, (6*s*(N:ℝ)/D + t*ε + markCost E D (z j)))
  · apply expect_le_expect
    intro j _
    apply (freeze_box (f i) (R i) (c i) q D s N (z j) (E i) (θ i j) ε
      (hf i) (hc i) hD hN he (hθ i j) y t).trans
    apply add_le_add le_rfl
    unfold markCost
    exact single_le_sum (f := fun a => 𝔼 w : Fin D × Fin D,
      if z j ∈ E a w.1.val w.2.val then (1:ℝ) else 0)
      (fun a _ => expect_nonneg fun w _ => by split <;> norm_num) (mem_univ i)
  · rw [expect_add_distrib,Fintype.expect_const]
    apply add_le_add _ hz
    gcongr

end Green9
