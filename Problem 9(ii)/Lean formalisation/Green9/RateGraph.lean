import Green9.APMixture
import Green9.APBlocks
import Green9.RateBudget
import Green9.RateLocal
import Green9.RateSubboxes
import Green9.APEmpirical

/-!
# Explicit threshold for a common progression partition on an interval

For fixed test complexity, family size, target accuracy and child length,
the parent threshold is uniform in the modulus and in the entire family.
The two steps and the length of one block determine this threshold.
-/
namespace Green9
open Finset
open scoped BigOperators

set_option maxHeartbeats 600000 in
private theorem interval_parameters (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (J A K m D : ℕ) (δ : ℝ)
    (hj : 1 ≤ J) (ha : 128*(2*J)^2 ≤ A) (ha' : 3*884 < A) (hk : 0 < K) (hd : 0 < δ)
    (hk' : (((n * (16*(2*J)^2):ℕ):ℝ) * (5/(K:ℝ)) ≤ δ^2))
    (ha'' : 5*(((n * (16*(2*J)^2):ℕ):ℝ)*(894/(A:ℝ))) ≤ δ)
    (hbudget : 1/(J:ℝ) + ((16*(2*J)^2:ℕ):ℝ) * (δ + (3*δ + δ)) ≤ ε)
    (hm : 0 < m) (hm₀ : mixtureBound (n*(16*(2*J)^2)) L δ ≤ m)
    (hD : 0 < D)
    (hboundary : 6*outerBound S J A n K (2*m) (δ/((2*m:ℕ):ℝ))*((2*m:ℕ):ℝ)/D ≤ δ) :
    let γ := δ/((2*m:ℕ):ℝ)
    let C := outerBound S J A n K (2*m) γ
    let Q := innerBound S J A n K (2*m) γ D
    ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [Nonempty ι],
      Fintype.card ι ≤ n → ∀ l : ℕ, Q+C*Q*m+1 ≤ l → l < p →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      APFit (range l) (fun i t => T i t) L ε := by
  intro γ C Q
  let k := 16*(2*J)^2
  have hkpos : 0 < k := by unfold k; positivity
  letI : NeZero k := ⟨hkpos.ne'⟩
  letI : NeZero K := ⟨hk.ne'⟩
  letI : NeZero D := ⟨hD.ne'⟩
  let R := 2*m
  have hR : 0 < R := by unfold R; positivity
  have hg : 0 < γ := div_pos hd (Nat.cast_pos.mpr hR)
  intro p hp ι hι hne hn l hl hp' T hT
  have hl' : 0 < l := by omega
  letI : NeZero l := ⟨hl'.ne'⟩
  let I := ι × Fin k
  have hi : Fintype.card I ≤ n*k := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨q,s,z,f,r,c,E,θ,hq,hq',hs,hs',hf,hc,ht,hemp,hbox⟩ :=
    rate_graph_subboxes S hS J A n K R hj ha ha' hk hR γ hg D hD
      (lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le hl)) hp' : Q < p) hn T hT (fun x : Fin l => (x.val:ZMod p))
  let U (i : I) (t : ℕ) := 𝔼 j, boxMean (f i) (r i) (c i) q D (z j) (t:ZMod p)
  let V (i : I) (t : ℕ) := graphAverage (f i) (r i) (c i) (t:ZMod p)
  have hi' : (Fintype.card I:ℝ) ≤ ((n*k:ℕ):ℝ) := by exact_mod_cast hi
  have hsample := empirical_range hl' U V hd hemp
    ((mul_le_mul_of_nonneg_right hi' (by positivity)).trans hk')
  have hmarks : 5*((Fintype.card I:ℝ)*(894/(A:ℝ))) ≤ δ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi'
      (by positivity : 0 ≤ 894/(A:ℝ))) (by norm_num : (0:ℝ) ≤ 5)).trans ha''
  have hstep : s*q*m ≤ l := (Nat.mul_le_mul_right m
    (Nat.mul_le_mul hs' hq')).trans ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le hl))
  have hfit : APFit (range l) U L (3*δ + δ) := by
    refine fit_shift_blocks (Nat.mul_pos hs hq) hm hstep ?_
    intro a b hb hb'
    choose W hw heq using fun i : I => frozen_mixture (s := s) (R := R)
      (D := D) (f i) (r i) (c i) q z (E i) (θ i) a (hf i) (hc i)
    have h' := rate_mixture_fit (n*k) L hL δ hd hi R b hR (Nat.le_trans hm₀ hb)
      (Nat.mul_le_mul_left 2 hb) hb' W hw
    refine h'.pointwise ?_
    intro i t ht'
    have htr : (t:ℝ) ≤ R := by exact_mod_cast (mem_range.mp ht').le.trans hb'
    have hγ : (t:ℝ)*γ ≤ δ :=
      (mul_le_mul_of_nonneg_right htr hg.le).trans_eq (mul_div_cancel₀ _ (by positivity))
    rw [← heq]
    unfold U
    simp only [Nat.cast_add,Nat.cast_mul]
    apply (hbox i a t).trans
    change 6*C*(R:ℝ)/D + t*γ + 5*((Fintype.card I:ℝ)*(894/(A:ℝ))) ≤ 3*δ
    linarith only [hγ,hmarks,hboundary]
  have hv : APFit (range l) V L (δ + (3*δ + δ)) := hfit.perturb hsample
  have htotal := APFit.sum (α := Fin k) (ι := ι) hv
  rw [Fintype.card_fin] at htotal
  apply APFit.mono _ hbudget
  exact htotal.pointwise (fun i x _ => ht i x)

theorem rate_graph_fit_interval (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [Nonempty ι],
      Fintype.card ι ≤ n → ∀ l : ℕ, graphIntervalBound S n L ε ≤ l → l < p →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      APFit (range l) (fun i t => T i t) L ε := by
  obtain ⟨hj,ha,ha',hk,hd,hk',ha'',hbudget⟩ := rate_ap_budget n ε he
  refine interval_parameters S hS n L hL ε (graphJ ε) (graphA n ε) (graphK n ε)
    (graphM n L ε) (graphD S n L ε) (graphDelta ε) hj ha ha' hk hd hk' ha'' hbudget
    (Nat.succ_pos _) (Nat.le_succ _) (Nat.succ_pos _) ?_
  have hD : 0 < graphD S n L ε := Nat.succ_pos _
  rw [div_le_iff₀ (Nat.cast_pos.mpr hD : (0:ℝ) < graphD S n L ε),mul_comm (graphDelta ε)]
  exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

end Green9
