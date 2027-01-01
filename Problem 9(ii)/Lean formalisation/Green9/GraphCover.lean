import Green9.APGraph
import Green9.APNormalize
import Green9.APCells

/-!
# Oscillation for the original graph tests on ordinary progressions

Uniformity is over the family, modulus, and location and step of the
parent. The target child length is fixed before the parent threshold.
The growth of that threshold is not asserted here.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem graph_fit (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {N p : ℕ} [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → B ≤ l → progression a q l ⊆ Icc 1 N →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      APFit (progression a q l) (fun i x => T i x) L ε := by
  obtain ⟨B,hB⟩ := graph_fit_interval S hS n L hL ε he
  refine ⟨B+L+2,?_⟩
  intro N p hp hnp a q l hq hl hP ι hι hn T ht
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
    have hf := hB hn l (by omega) (by omega : l < p)
      (fun i x => T i (a+(q:ZMod p)*x)) (fun i => (ht i).affine a q hne)
    apply APFit.map hq
    simpa only [Nat.cast_add,Nat.cast_mul] using hf

/-- Uniform joint mean oscillation on an exact common cover. -/
theorem graph_cover (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {N p : ℕ} [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → B ≤ l → progression a q l ⊆ Icc 1 N →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (m : ℕ) (v : Fin m → ZMod p → ℝ) (b : ι → Fin m → ℝ),
        (∀ k, GoodCell N p (Real.log (2*(N:ℝ)) / Real.log (2*(L:ℝ))) (v k)) ∧
        (∀ x, ∑ k, v k x = indicator p (progression a q l) x) ∧
        ∀ i, oscillation v (b i) (T i) 1 ≤ ε * (𝔼 x, indicator p (progression a q l) x) := by
  obtain ⟨B,hB⟩ := graph_fit S hS n L hL ε he
  refine ⟨B,?_⟩
  intro N p hp hnp a q l hq hl hP ι hι hn T ht
  exact APFit.cells (T := T) (hB hnp a q l hq hl hP hn T ht) hP hnp hL le_rfl

/-- The family budget and accuracy of GraphRegularity, with the
minimum child length L fixed before the parent threshold. -/
theorem graph_oscillation (S : ℝ) (hS : 128 ≤ S) (L : ℕ) (hL : 0 < L) :
    ∃ B : ℕ, ∀ {N p : ℕ} [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → B ≤ l → progression a q l ⊆ Icc 1 N →
      ∀ {ι : Type} [Fintype ι], (Fintype.card ι : ℝ) ≤ S^2000 →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∃ (m : ℕ) (v : Fin m → ZMod p → ℝ) (b : ι → Fin m → ℝ),
        (∀ k, GoodCell N p (Real.log (2*(N:ℝ)) / Real.log (2*(L:ℝ))) (v k)) ∧
        (∀ x, ∑ k, v k x = indicator p (progression a q l) x) ∧
        ∀ i, oscillation v (b i) (T i) 1 ≤
          (1 / S^2000) * (𝔼 x, indicator p (progression a q l) x) := by
  have hs : 0 < S := by linarith
  obtain ⟨B,hB⟩ := graph_cover S hS ⌈S^2000⌉₊ L hL (1/S^2000) (by positivity)
  refine ⟨B,?_⟩
  intro N p hp hnp a q l hq hl hP ι hι hn T ht
  have hc : Fintype.card ι ≤ ⌈S^2000⌉₊ := by
    exact_mod_cast hn.trans (Nat.le_ceil _)
  exact hB hnp a q l hq hl hP hc T ht

end Green9
