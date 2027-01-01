import Green9.GraphReduction

/-!
# An unconditional alternative

A counterexample to the logarithmic upper bound would force bad lists
of bounded graph averages with arbitrarily large length exponents.
All quantifiers on the progression, graph and approximation are explicit.
-/

namespace Green9
open Finset
open scoped BigOperators

theorem failure_forces_bad_graphs (h : ¬Problem9ii) (K : ℝ) (e : ℕ)
    (hK : 128 ≤ K) (he : 1 ≤ e) :
    ∃ (N p : ℕ) (_ : Fact p.Prime), 2 ≤ N ∧ 8 * N < p ∧ p ≤ 16 * N ∧
    ∃ S : ℝ, K ≤ S ∧ S^(2*e) ≤ Real.log (2 * (N : ℝ)) ∧
    ∃ a q l : ℕ, 0 < q ∧ 1 ≤ l ∧ progression a q l ⊆ Icc 1 N ∧
      Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^e ∧
    ∃ (ι : Type) (_ : Fintype ι), (Fintype.card ι : ℝ) ≤ S^2000 ∧
    ∃ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) ∧
      ∀ (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : ι → Fin n → ℝ),
        (∀ k, GoodCell N p (S^(2*e)) (v k)) →
        (∀ x, ∑ k, v k x = indicator p (progression a q l) x) →
        ∃ i, (1 / S^2000) * (𝔼 x, indicator p (progression a q l) x) <
          oscillation v (b i) (T i) 1 := by
  by_contra! hnone
  apply h
  apply problem9ii_of_graphRegularity
  refine ⟨K,e,hK,he,?_⟩
  intro N p hp hN hlo hhi S hs hsize a q l hq hl hP hratio ι hι hcard T ht
  exact hnone N p hp hN hlo hhi S hs hsize a q l hq hl hP hratio ι hι hcard T ht

end Green9
