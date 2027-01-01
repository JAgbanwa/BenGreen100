import Green9.SampledApprox

/-!
# A simultaneous approximation theorem for the original graph tests

All the inputs are those of a bounded list of graph tests and an
arbitrary map enumerating points of interest. In particular there is
no hypothesis on recurrence, completion or a regularity principle.
-/
namespace Green9
open Finset
open scoped BigOperators

/-- The order of the parameters lets one make the box boundary cost
small. The argument does not bound Q by a fixed power of D. -/
theorem graph_subboxes (S : ℝ) (hS : 128 ≤ S)
    (J L n K N : ℕ) (hj : 1 ≤ J) (hl : 128*(2*J)^2 ≤ L) (hL : 3*884 < L)
    (hK : 0 < K) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ D : ℕ, 0 < D → ∃ Q : ℕ, ∀ {p : ℕ} [Fact p.Prime], Q < p →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι], Fintype.card ι ≤ n →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      ∀ {X : Type} [Fintype X] [Nonempty X] (x : X → ZMod p),
      let I := ι × Fin (16*(2*J)^2)
      ∃ (q s : ℕ) (z : Fin K → ZMod p × ZMod p)
        (f : I → ZMod p → ℝ) (R : I → ZMod p → ZMod p → ZMod p)
        (c : I → ZMod p → ZMod p → ℂ) (E : I → ℕ → ℕ → Finset (ZMod p × ZMod p))
        (θ : I → Fin K → ℕ → ℕ → ZMod p),
        1 ≤ q ∧ q ≤ Q ∧ 1 ≤ s ∧ s ≤ B ∧
        (∀ i y, |f i y| ≤ 1) ∧ (∀ i h k, ‖c i h k‖ ≤ 1) ∧
        (∀ i y, |T i y - ∑ j, graphAverage (f (i,j)) (R (i,j)) (c (i,j)) y| ≤ 1/(J:ℝ)) ∧
        (𝔼 w : I × X, ((𝔼 j, boxMean (f w.1) (R w.1) (c w.1) q D (z j) (x w.2)) -
          graphAverage (f w.1) (R w.1) (c w.1) (x w.2))^2) ≤ 5/(K:ℝ) ∧
        ∀ i y (t : ℕ),
          |(𝔼 j, boxMean (f i) (R i) (c i) q D (z j) (y+(s:ZMod p)*q*t)) -
           (𝔼 j, frozenBox (f i) (R i) (c i) q D s N (z j) (E i) (θ i j) y t)| ≤
          6*B*(N:ℝ)/D + t*ε + 5*((Fintype.card I : ℝ)*(894/(L:ℝ))) := by
  obtain ⟨B,hB⟩ := graph_frequencies S hS J L n K N hj hl hL ε he
  refine ⟨B,fun D hD => ?_⟩
  obtain ⟨Q,hQ⟩ := hB D
  refine ⟨Q,?_⟩
  intro p hp hlarge ι hι hne hn T ht X hX hnX x
  haveI : NeZero (16*(2*J)^2) := ⟨by positivity⟩
  obtain ⟨q,f,R,c,hq,hq',hf,hc,hfreq,he'⟩ := hQ hlarge hn T ht
  obtain ⟨E,z,s,θ,hs,hs',herr,ha⟩ :=
    sampled_approx f R c q L K B D N ε hf hc (by omega) hK hD hN he.le hfreq x
  exact ⟨q,s,z,f,R,c,E,θ,hq,hq',hs,hs',hf,hc,he',herr,ha⟩

end Green9
