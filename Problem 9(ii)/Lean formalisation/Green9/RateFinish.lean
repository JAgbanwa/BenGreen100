import Green9.RateGraphCover
import Green9.Cost
import Green9.CoverLength

/-!
# Translating the explicit graph cost into the logarithmic length ratio

One exponent works for every parent and the integer length supplied by
cover_length is chosen before the graph tests. The same partition is
therefore available for every member of the family simultaneously.
-/
namespace Green9

theorem graphRegularity_of_lengthCost
    (h : LengthCost (fun x => (graphBound x.S ⌈x.S^2000⌉₊ x.L (1/x.S^2000) : ℝ))) :
    GraphRegularity := by
  obtain ⟨c,hc⟩ := h
  refine ⟨128,c+2,le_rfl,by omega,?_⟩
  intro N p hp _ hp' _ S hS hN a q l hq hl hP hr ι hι hn T ht
  have hs : 0 < S := by linarith
  obtain ⟨L,hL,hcost,hgoal⟩ := cover_length N l c (by linarith : 8 ≤ S) hl hN hr
  obtain ⟨d,hd,_,hB⟩ := hc ⟨S,L,hS,hL⟩
  change (d:ℝ) ≤ S^c at hd
  change (graphBound S ⌈S^2000⌉₊ L (1/S^2000):ℝ) ≤ (S*(L:ℝ))^d at hB
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (S*(L:ℝ)) :=
    Real.log_nonneg ((by linarith : 1 ≤ S).trans (le_mul_of_one_le_right hs.le hL'))
  have hlen : (S*(L:ℝ))^d ≤ (l:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_right hd hlog).trans hcost
  have hb : graphBound S ⌈S^2000⌉₊ L (1/S^2000) ≤ l := by exact_mod_cast hB.trans hlen
  have hcard : Fintype.card ι ≤ ⌈S^2000⌉₊ := by exact_mod_cast hn.trans (Nat.le_ceil _)
  have hnp : N < p := by omega
  have hfit := rate_graph_fit S hS ⌈S^2000⌉₊ L hL (1/S^2000) (by positivity)
    hnp a q l hq hb hP hcard T ht
  exact APFit.cells (T := T) hfit hP hnp hL hgoal

end Green9
