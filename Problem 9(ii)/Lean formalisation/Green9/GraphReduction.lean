import Green9.TermCount
import Green9.PieceCosts

/-!
# Reduction to joint approximation of graph averages

The decomposition proved here is unconditional. The still missing
statement concerns bounded graph averages on ordinary progressions.
It refers only to the cardinalities and graph sumsets of the slices.
-/
namespace Green9
noncomputable section
open scoped BigOperators
open Finset
variable {p N : ℕ} [NeZero p] {S J : ℝ}

/-- A bounded summand with two shift variables. Each nonempty slice
has size at least p/S^1100 and graph sumset size at most S^17000 p. -/
def GraphTest (S : ℝ) (T : ZMod p → ℝ) : Prop :=
  ∃ (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (V : Finset (ZMod p × ZMod p)),
    (∀ x, |f x| ≤ 1) ∧ (∀ h k, ‖c h k‖ ≤ 1) ∧
    GoodRows (S^17000) (1 / S^1100) r V ∧
    GoodRows (S^17000) (1 / S^1100) (flip r) (swapSet V) ∧
    T = graphAverage f r (mask c V)

private theorem relax_rows {B τ : ℝ} {r : ZMod p → ZMod p → ZMod p}
    {V : Finset (ZMod p × ZMod p)} (ht : 1 / S^1100 ≤ τ) (hb : B ≤ S^17000)
    (h : GoodRows B τ r V) : GoodRows (S^17000) (1 / S^1100) r V := by
  intro i
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  exact ⟨(h i).1.imp_right ((mul_le_mul_of_nonneg_right ht hp).trans),
    (h i).2.trans (mul_le_mul_of_nonneg_right hb hp)⟩

theorem IsGraphTerm.graphTest {T : ZMod p → ℝ} (h : IsGraphTerm S T) (hS : 128 ≤ S) :
    GraphTest S T := by
  obtain ⟨f,r,c,V,hf,hc,hV,rfl⟩ := h
  obtain ⟨ht,h₁,h₂⟩ := piece_costs hS
  exact ⟨f,r,c,V,hf,hc,relax_rows ht h₁ hV.1,relax_rows ht h₂ hV.2,rfl⟩

/-- All tests in the model budget are approximated at once. There is no
analytic regularity assumption in this theorem. -/
theorem bounded_graph_decomposition (hJ : 128 ≤ J) (hS : J ≤ S)
    (ts : Fin (testBudget J) → ZMod p → ℝ) (hts : ∀ j, ts j ∈ dualTests p) :
    (Fintype.card (Fin (testBudget J) × TermIndex S) : ℝ) ≤ S^2000 ∧
    ∃ T : Fin (testBudget J) → TermIndex S → ZMod p → ℝ,
      (∀ j i, GraphTest S (T j i)) ∧
      ∀ j x, |ts j x - ∑ i, T j i x| ≤ fineTol S / 2 := by
  have hs := hJ.trans hS
  choose T hT he using fun j => dual4_decomposition hs (ts j) (hts j)
  refine ⟨?_,T,fun j i => (hT j i).graphTest hs,he⟩
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact term_list_bound hJ hS

/-- The outstanding analytic estimate. The approximation must use the
same cells for every function in the list. This proposition is an input,
with no term asserting it in the formalisation. -/
def GraphRegularity : Prop :=
  ∃ (K : ℝ) (e : ℕ), 128 ≤ K ∧ 1 ≤ e ∧
  ∀ (N p : ℕ) [Fact p.Prime], 2 ≤ N → 8 * N < p → p ≤ 16 * N →
  ∀ S : ℝ, K ≤ S → S^(2*e) ≤ Real.log (2 * (N : ℝ)) →
  ∀ a q l : ℕ, 0 < q → 1 ≤ l → progression a q l ⊆ Icc 1 N →
    Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^e →
  ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ S^2000 →
  ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
    ∃ (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : ι → Fin n → ℝ),
      (∀ k, GoodCell N p (S^(2*e)) (v k)) ∧
      (∀ x, ∑ k, v k x = indicator p (progression a q l) x) ∧
      ∀ i, oscillation v (b i) (T i) 1 ≤
        (1 / S^2000) * (𝔼 x, indicator p (progression a q l) x)

theorem local_of_graphRegularity (reg : GraphRegularity) : LocalRegularity := by
  obtain ⟨K,e,hK,he,H⟩ := reg
  refine ⟨K,e,hK,he,?_⟩
  intro N p hp hn hlo hhi J S hj hjs hlarge ts hts a q l hq hl hP hratio
  have hs := hK.trans (hj.trans hjs)
  obtain ⟨hsize,T,hT,ht⟩ := bounded_graph_decomposition (hK.trans hj) hjs ts hts
  obtain ⟨n,v,b,hv,hm,hb⟩ := H N p hn hlo hhi S (hj.trans hjs) hlarge a q l hq hl hP
    hratio _ hsize (fun z => T z.1 z.2) (fun z => hT z.1 z.2)
  have hu (x) : 0 ≤ indicator p (progression a q l) x := by
    unfold indicator
    split <;> norm_num
  refine split_of_sum ts _ T (by linarith) (term_count_pos S) hu ht n v
    (fun j i => b (j,i)) hv hm ?_
  intro j i
  exact (hb (j,i)).trans (mul_le_mul_of_nonneg_right (term_error_bound hs)
    (expect_nonneg fun x _ => hu x))

theorem problem9ii_of_graphRegularity (reg : GraphRegularity) : Problem9ii :=
  problem9ii_of_local (local_of_graphRegularity reg)

theorem r5_bound_of_graphRegularity (reg : GraphRegularity) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c :=
  r5_bound_of_local (local_of_graphRegularity reg)

end
end Green9
