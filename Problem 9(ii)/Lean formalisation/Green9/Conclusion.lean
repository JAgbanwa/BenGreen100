import Green9.RateFinish
import Green9.CostGraph

/-!
# Five-term arithmetic progressions

The explicit graph bound is small enough for the logarithmic length
selection. This supplies the joint graph estimate used by the earlier
reductions. None of the theorems below takes an analytic hypothesis.
-/
namespace Green9

/-- Explicit recurrence with the entire bound and character written out. -/
theorem power_return_explicit :
    ∀ n d : ℕ, (d = 2 ∨ d = 3) → ∀ ε : ℝ, 0 < ε →
      ∀ p : ℕ, ∀ [NeZero p], ∀ F : Finset (ZMod p), F.card ≤ n →
        ∃ t : ℕ, 1 ≤ t ∧
          t ≤ (100 + n + ⌈((n:ℝ) + 1) / ε⌉₊) ^ (11200000 * (n + 1)^2) ∧
          ∀ a ∈ F, ‖ZMod.stdAddChar ((t : ZMod p)^d * a) - 1‖ ≤ ε := by
  intro n d hd ε he p hp F hF
  obtain ⟨t,ht,hu,ha⟩ := power_return n d hd ε he F hF
  rw [hitBound_eq] at hu
  exact ⟨t,ht,hu,fun _ h => (le_maxPhase F t d h).trans ha⟩

/-- A single exponent controls all scales and all requested minimum lengths. -/
theorem graph_threshold :
    ∃ c : ℕ, ∀ S : ℝ, 128 ≤ S → ∀ L : ℕ, 1 ≤ L →
      (graphBound S ⌈S^2000⌉₊ L (1/S^2000) : ℝ) ≤ (S * L) ^ (S^c) := by
  obtain ⟨c,hc⟩ := Cost.target
  refine ⟨c,fun S hS L hL => ?_⟩
  obtain ⟨d,hd,_,hu⟩ := hc ⟨S,L,hS,hL⟩
  change (d:ℝ) ≤ S^c at hd
  change (graphBound S ⌈S^2000⌉₊ L (1/S^2000) : ℝ) ≤ (S * L)^d at hu
  have hbase : 1 ≤ S * L := one_le_mul_of_one_le_of_one_le
    (by linarith only [hS] : 1 ≤ S) (by exact_mod_cast hL : 1 ≤ (L:ℝ))
  have he := Real.rpow_le_rpow_of_exponent_le hbase hd
  rw [Real.rpow_natCast] at he
  exact hu.trans he

/-- Exact disjoint partition at the stated quantitative parent length. -/
theorem common_progression_cover :
    ∃ c : ℕ, ∀ S : ℝ, 128 ≤ S → ∀ L : ℕ, 1 ≤ L →
      ∀ N p : ℕ, ∀ [Fact p.Prime], N < p →
      ∀ a q l : ℕ, 0 < q → (S * L) ^ (S^c) ≤ (l:ℝ) →
        progression a q l ⊆ Finset.Icc 1 N →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ S^2000 →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
        APFit (progression a q l) (fun i x => T i x) L (1/S^2000) := by
  obtain ⟨c,hc⟩ := graph_threshold
  refine ⟨c,?_⟩
  intro S hs L hl N p hp hnp a q l hq hlen hsub ι hι hcard T ht
  have hS : 0 < S := by linarith
  have hb : graphBound S ⌈S^2000⌉₊ L (1/S^2000) ≤ l :=
    Nat.cast_le.mp ((hc S hs L hl).trans hlen)
  exact rate_graph_fit S hs ⌈S^2000⌉₊ L hl (1/S^2000) (by positivity)
    hnp a q l hq hb hsub (Nat.cast_le.mp (hcard.trans (Nat.le_ceil _))) T ht

theorem graphRegularity : GraphRegularity :=
  graphRegularity_of_lengthCost Cost.target

theorem localRegularity : LocalRegularity :=
  local_of_graphRegularity graphRegularity

theorem unweightedRegularity : UnweightedRegularity :=
  unweighted_of_local localRegularity

theorem dualRegularity : DualRegularity :=
  dualRegularity_of_unweighted unweightedRegularity

theorem problem9ii : Problem9ii :=
  problem9ii_of_graphRegularity graphRegularity

/-- A power of a logarithm saving for the largest five-term progression-free set. -/
theorem r5_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c :=
  r5_bound_of_graphRegularity graphRegularity

/-- The same bound with both the interval and the progression written out. -/
theorem five_term_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
        (∀ a d : ℕ, (∀ i : ℕ, i < 5 → a + i*d ∈ A) → d = 0) →
        (A.card : ℝ) ≤ C * N / (Real.log N) ^ c :=
  problem9ii

end Green9
