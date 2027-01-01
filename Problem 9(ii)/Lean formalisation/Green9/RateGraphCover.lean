import Green9.RateGraph
import Green9.APNormalize
import Green9.APCells

/-!
# Effective oscillation for graph tests on ordinary progressions

Uniformity is over the family, modulus, and location and step of the
parent. The target child length is fixed before the parent threshold.
All three conclusions use the same explicit parent threshold.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem rate_graph_fit (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∀ {N p : ℕ} [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → graphBound S n L ε ≤ l → progression a q l ⊆ Icc 1 N →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      APFit (progression a q l) (fun i x => T i x) L ε := by
  intro N p hp hnp a q l hq hl hP ι hι hn T ht
  unfold graphBound at hl
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨Unit,inferInstance,fun _ => a,fun _ => q,fun _ => l,fun _ _ => 0,
      fun _ => ⟨hq,by change L ≤ l; omega,Subset.refl _⟩,fun x hx => ⟨(),hx,fun _ _ => rfl⟩,?_⟩
    exact fun i => isEmptyElim i
  | inr h =>
    have hlen := card_le_card hP
    rw [progression_card hq,Nat.card_Icc] at hlen
    have hu : a+(2-1)*q ∈ progression a q l :=
      mem_image.mpr ⟨2,mem_Icc.mpr ⟨by decide,by omega⟩,rfl⟩
    have hq' := (mem_Icc.mp (hP hu)).2
    norm_num at hq'
    have hne : (q:ZMod p) ≠ 0 := by
      intro hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega : q < p), ZMod.val_zero] at hh
      omega
    have hf := rate_graph_fit_interval S hS n L hL ε he hn l (by omega) (by omega : l < p)
      (fun i x => T i (a+(q:ZMod p)*x)) (fun i => (ht i).affine a q hne)
    apply APFit.map hq
    simpa only [Nat.cast_add,Nat.cast_mul] using hf

/-- Uniform joint mean oscillation on an exact common cover. -/
theorem rate_graph_cover (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∀ {N p : ℕ} [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → graphBound S n L ε ≤ l → progression a q l ⊆ Icc 1 N →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (m : ℕ) (v : Fin m → ZMod p → ℝ) (b : ι → Fin m → ℝ),
        (∀ k, GoodCell N p (Real.log (2*(N:ℝ)) / Real.log (2*(L:ℝ))) (v k)) ∧
        (∀ x, ∑ k, v k x = indicator p (progression a q l) x) ∧
        ∀ i, oscillation v (b i) (T i) 1 ≤ ε * (𝔼 x, indicator p (progression a q l) x) := by
  intro N p hp hnp a q l hq hl hP ι hι hn T ht
  exact APFit.cells (T := T) (rate_graph_fit S hS n L hL ε he hnp a q l hq hl hP hn T ht)
    hP hnp hL le_rfl

/-- The family budget and accuracy of GraphRegularity, with the
minimum child length L fixed before the parent threshold. -/
theorem rate_graph_oscillation (S : ℝ) (hS : 128 ≤ S) (L : ℕ) (hL : 0 < L) :
    ∀ {N p : ℕ} [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → graphBound S ⌈S^2000⌉₊ L (1/S^2000) ≤ l → progression a q l ⊆ Icc 1 N →
      ∀ {ι : Type} [Fintype ι], (Fintype.card ι : ℝ) ≤ S^2000 →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (m : ℕ) (v : Fin m → ZMod p → ℝ) (b : ι → Fin m → ℝ),
        (∀ k, GoodCell N p (Real.log (2*(N:ℝ)) / Real.log (2*(L:ℝ))) (v k)) ∧
        (∀ x, ∑ k, v k x = indicator p (progression a q l) x) ∧
        ∀ i, oscillation v (b i) (T i) 1 ≤
          (1 / S^2000) * (𝔼 x, indicator p (progression a q l) x) := by
  have hs : 0 < S := by linarith
  intro N p hp hnp a q l hq hl hP ι hι hn T ht
  have hc : Fintype.card ι ≤ ⌈S^2000⌉₊ := by
    exact_mod_cast hn.trans (Nat.le_ceil _)
  exact rate_graph_cover S hS ⌈S^2000⌉₊ L hL (1/S^2000) (by positivity)
    hnp a q l hq hl hP hc T ht

end Green9
