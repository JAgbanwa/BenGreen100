import Green9.PowerBudget
import Green9.WeylInverse
import Green9.Detect

/-!
# Quantitative simultaneous square and cube recurrence

For at most n cyclic frequencies and chord tolerance ε, the search
length is bounded by (100+n+⌈(n+1)/ε⌉)^(11200000*(n+1)^2).
Neither the base nor the exponent depends on the cyclic modulus.
-/
namespace Green9
open Finset
variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

theorem miss_relation {K n d : ℕ} (hk : 100 ≤ K) (hn : Fintype.card ι ≤ n)
    (hn' : n ≤ K) (hd : d=2 ∨ d=3) :
    MissRelation ι p K (pivotBound n K) d := by
  intro N hN x hmiss
  obtain ⟨u,hu,hs,hlarge⟩ := detect_frequency x hk (hn.trans hn') hN hmiss
  have hK : 2 ≤ (K:ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
  have hc : 2 ≤ (K:ℝ)^(20*(Fintype.card ι+1)) :=
    hK.trans (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨b,hb,hb',herr⟩ := weyl_inverse (pairing u x) hd hN hc hs
  have hle : ((K:ℝ)^(20*(Fintype.card ι+1)))^40000 ≤ (pivotBound n K : ℝ) := by
    unfold pivotBound
    rw [Nat.cast_pow,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ (K:ℝ)) (by omega)) _
  refine ⟨u,b,hu,?_,hb,Nat.cast_le.mp (hb'.trans hle),herr.trans hle⟩
  intro hzero
  change 1 ≤ (N:ℝ)^d * phaseErr (pairing u x) at hlarge
  rw [hzero,phaseErr_zero,mul_zero] at hlarge
  norm_num at hlarge

theorem power_return (n d : ℕ) (hd : d=2 ∨ d=3) (ε : ℝ) (he : 0 < ε) :
    ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ hitBound n ε ∧ maxPhase S t d ≤ ε := by
  intro p hp S hn
  have hn' : Fintype.card S ≤ n := by simpa using hn
  obtain ⟨hK,hK',he'⟩ := resolution_spec n he
  obtain ⟨t,ht,ht',herr⟩ := power_budget hd hK hn' hK'
    (miss_relation hK hn' hK' hd) (fun i : S => i.val)
  exact ⟨t,ht,ht',maxPhase_le _ _ _ he.le (fun a ha => (herr ⟨a,ha⟩).trans he')⟩

end Green9
