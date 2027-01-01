import Green9.Initial
import Green9.Assemble

/-!
# A sufficient estimate on a single ordinary progression

The local input asks for an approximation under uniform measure on a
single progression. It does not involve a record, a set of small density,
or the weighted function f. The split may be fractional, with equalities
pointwise, so no rounding loss accumulates through successive levels.
-/
namespace Green9
noncomputable section
open scoped BigOperators
open Finset
variable {N p m e : ℕ} [NeZero p] {S J D : ℝ} {ts : Fin m → ZMod p → ℝ}

/-- The child cells resolve one nonnegative function u. The error in this
definition is bounded relative to the mass of u. -/
def Split (N : ℕ) (D S : ℝ) (ts : Fin m → ZMod p → ℝ) (u : ZMod p → ℝ) : Prop :=
  ∃ (l : ℕ) (v : Fin l → ZMod p → ℝ) (b : Fin m → Fin l → ℝ),
    (∀ k, GoodCell N p D (v k)) ∧ (∀ x, ∑ k, v k x = u x) ∧
    ∀ j, oscillation v (b j) (ts j) 1 ≤ fineTol S * (𝔼 x, u x)

/-- A sufficient local analytic input, currently unproved. At scale S the
parent has logarithmic length ratio at most S^e. The allowed child ratio
is S^(2e). Only the indicator of the parent occurs in the error estimate. -/
def LocalRegularity : Prop :=
  ∃ (K : ℝ) (e : ℕ), 128 ≤ K ∧ 1 ≤ e ∧
  ∀ (N p : ℕ) [Fact p.Prime], 2 ≤ N → 8 * N < p → p ≤ 16 * N →
  ∀ J S : ℝ, K ≤ J → J ≤ S → S^(2*e) ≤ Real.log (2 * (N : ℝ)) →
  ∀ ts : Fin (testBudget J) → ZMod p → ℝ, (∀ j, ts j ∈ dualTests p) →
  ∀ a q l : ℕ, 0 < q → 1 ≤ l → progression a q l ⊆ Icc 1 N →
    Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^e →
    Split N (S^(2*e)) S ts (indicator p (progression a q l))

theorem GoodCell.scale {u : ZMod p → ℝ} (hu : GoodCell N p D u)
    {w : ℝ} (hw : 0 ≤ w) : GoodCell N p D (fun x => w * u x) := by
  rcases hu with ⟨a,q,l,hq,hl,hP,hR,t,ht,rfl⟩ | hext
  · exact Or.inl ⟨a,q,l,hq,hl,hP,hR,w*t,mul_nonneg hw ht,funext fun x => (mul_assoc _ _ _).symm⟩
  · exact Or.inr fun x => ⟨mul_nonneg hw (hext x).1,
      fun hx => by simp only [(hext x).2 hx, mul_zero]⟩

theorem Split.scale {u : ZMod p → ℝ} (h : Split N D S ts u)
    {w : ℝ} (hw : 0 ≤ w) : Split N D S ts (fun x => w * u x) := by
  obtain ⟨l,v,b,hv,hm,ho⟩ := h
  refine ⟨l,fun k x => w * v k x,b,fun k => (hv k).scale hw,?_,?_⟩
  · intro x
    rw [← mul_sum, hm]
  intro j
  have he : oscillation (fun k x => w * v k x) (b j) (ts j) 1 =
      w * oscillation v (b j) (ts j) 1 := by
    unfold oscillation
    simp only [Pi.one_apply, mul_one, mul_assoc, ← mul_expect, ← mul_sum]
  rw [he, ← mul_expect, mul_left_comm (fineTol S)]
  exact mul_le_mul_of_nonneg_left (ho j) hw

theorem unweighted_of_local (h : LocalRegularity) : UnweightedRegularity := by
  obtain ⟨K,e,hK,he,H⟩ := h
  refine ⟨K,2*e,hK,by omega,?_⟩
  intro N p hp hn hlo hhi J hJ hL ts hts
  have splitCell (S : ℝ) (hs : J ≤ S) (hl : S^(2*e) ≤ Real.log (2 * (N : ℝ)))
      (D : ℝ) (hd : D ≤ S^e) (u : ZMod p → ℝ) (hu : GoodCell N p D u) :
      Split N (S^(2*e)) S ts u := by
    rcases hu with ⟨a,q,l,hq,hl',hP,hR,w,hw,rfl⟩ | hext
    · exact (H N p hn hlo hhi J S hJ hs hl ts hts a q l hq hl' hP (hR.trans hd)).scale hw
    · obtain ⟨n,v,b,hv,hm,ho⟩ := exterior_split hext ts (S^(2*e))
      exact ⟨n,v,b,hv,hm,fun j => (ho j).trans_le
        (mul_nonneg (fineTol_pos (by linarith : 0 < S)).le
          (expect_nonneg fun x _ => (hext x).1))⟩
  constructor
  · obtain ⟨n,u,hu,hm⟩ := initial_cells (p := p) hn
    obtain ⟨b,_⟩ := assemble (N := N) (d := 2*e) (S := J) (ts := ts) u hm
      (fun i => splitCell J le_rfl hL 1 (one_le_pow₀ (by linarith)) _ (hu i))
    exact ⟨b⟩
  · intro S hs hl a
    have hs2 : J ≤ S^2 := by nlinarith
    exact assemble a.cell a.mass
      (fun i => splitCell (S^2) hs2 hl (S^(2*e)) (pow_mul S 2 e).le _ (a.good i))

/-- The outstanding analytic statement is an explicit hypothesis. -/
theorem r5_bound_of_local (h : LocalRegularity) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c :=
  r5_bound_of_unweighted (unweighted_of_local h)

theorem problem9ii_of_local (h : LocalRegularity) : Problem9ii :=
  problem9ii_iff_r5.mpr (r5_bound_of_local h)

end
end Green9
