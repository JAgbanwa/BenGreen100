import Green9.APMixture
import Green9.APBlocks
import Green9.APBudget
import Green9.APEmpirical

/-!
# Unconditional common progression partitions for graph tests

For fixed test complexity, family size, target accuracy and child length,
the parent threshold is uniform in the modulus and in the entire family.
No growth estimate for the threshold is part of this theorem.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem graph_fit_interval (S : ℝ) (hS : 128 ≤ S) (n L : ℕ) (hL : 0 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [Nonempty ι],
      Fintype.card ι ≤ n → ∀ l : ℕ, B ≤ l → l < p →
      ∀ T : ι → ZMod p → ℝ, (∀ i, GraphTest S (T i)) →
      APFit (range l) (fun i t => T i t) L ε := by
  obtain ⟨J,A,K,δ,hj,ha,ha',hk,hd,hk',ha'',hbudget⟩ := ap_budget n ε he
  let k := 16*(2*J)^2
  have hkpos : 0 < k := by unfold k; positivity
  letI : NeZero k := ⟨hkpos.ne'⟩
  letI : NeZero K := ⟨hk.ne'⟩
  obtain ⟨m₀,hm₀⟩ := mixture_fit (n*k) L hL δ hd
  let m := m₀ + 1
  let R := 2*m
  have hm : 0 < m := Nat.succ_pos _
  have hR : 0 < R := by unfold R; positivity
  let γ := δ / (R:ℝ)
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨C,hC⟩ := graph_subboxes S hS J A n K R hj ha ha' hk hR γ hg
  let D := ⌈6*C*(R:ℝ)/δ⌉₊+1
  have hD : 0 < D := Nat.succ_pos _
  letI : NeZero D := ⟨hD.ne'⟩
  have hboundary : 6*C*(R:ℝ)/D ≤ δ := by
    rw [div_le_iff₀ (by positivity),mul_comm δ]
    exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  obtain ⟨Q,hQ⟩ := hC D hD
  refine ⟨Q+C*Q*m+1,?_⟩
  intro p hp ι hι hne hn l hl hp' T hT
  have hl' : 0 < l := by omega
  letI : NeZero l := ⟨hl'.ne'⟩
  let I := ι × Fin k
  have hi : Fintype.card I ≤ n*k := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨q,s,z,f,r,c,E,θ,hq,hq',hs,hs',hf,hc,ht,hemp,hbox⟩ :=
    hQ (by omega : Q < p) hn T hT (fun x : Fin l => (x.val:ZMod p))
  let U (i : I) (t : ℕ) := 𝔼 j, boxMean (f i) (r i) (c i) q D (z j) (t:ZMod p)
  let V (i : I) (t : ℕ) := graphAverage (f i) (r i) (c i) (t:ZMod p)
  have hi' : (Fintype.card I:ℝ) ≤ ((n*k:ℕ):ℝ) := by exact_mod_cast hi
  have hsample := empirical_range hl' U V hd hemp
    ((mul_le_mul_of_nonneg_right hi' (by positivity)).trans hk')
  have hmarks : 5*((Fintype.card I:ℝ)*(894/(A:ℝ))) ≤ δ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi'
      (by positivity : 0 ≤ 894/(A:ℝ))) (by norm_num : (0:ℝ) ≤ 5)).trans ha''
  have hstep : s*q*m ≤ l := (Nat.mul_le_mul_right m
    (Nat.mul_le_mul hs' hq')).trans (by omega)
  have hfit : APFit (range l) U L (3*δ + δ) := by
    refine fit_shift_blocks (Nat.mul_pos hs hq) hm hstep ?_
    intro a b hb hb'
    choose W hw heq using fun i : I => frozen_mixture (s := s) (R := R)
      (D := D) (f i) (r i) (c i) q z (E i) (θ i) a (hf i) (hc i)
    have h' := hm₀ hi R b hR (Nat.le_trans (Nat.le_succ _) hb)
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

end Green9
