import Green9.PivotChain
import Green9.RateDefs

/-! # Explicit polynomial exponent for the rank descent -/
namespace Green9
open Finset Matrix
variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι] {K n d : ℕ}

theorem resolution_spec {ε : ℝ} (n : ℕ) (he : 0 < ε) :
    100 ≤ resolution n ε ∧ n ≤ resolution n ε ∧
    ((n:ℝ)+1)/(resolution n ε:ℝ) ≤ ε := by
  unfold resolution
  refine ⟨by omega,by omega,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ he).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))

theorem power_budget (hd : d=2 ∨ d=3) (hk : 100 ≤ K) (hn : Fintype.card ι ≤ n)
    (hn' : n ≤ K) (hmiss : MissRelation ι p K (pivotBound n K) d) (a : ι → ZMod p) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ (pivotBound n K)^(14*(n+1)) ∧ ∀ i,
      phaseErr ((t:ZMod p)^d * a i) ≤ ((n:ℝ)+1)/K := by
  classical
  have hk' : 1 ≤ K := by omega
  have h₁ : K ≤ pivotBound n K := by
    unfold pivotBound
    rw [← pow_mul]
    exact Nat.le_self_pow (by omega) _
  have h₂ : K^(21 * Fintype.card ι) ≤ pivotBound n K := by
    unfold pivotBound
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hk' (by omega)
  have hA : SmallRows K (1 : Matrix ι ι ℤ) := by
    intro i j
    have hu : 1 ≤ (K:ℤ)^20 := one_le_pow₀ (by exact_mod_cast hk')
    rw [Matrix.one_apply]
    split <;> simp
    omega
  exact pivot_chain hk' (hn.trans hn') h₁ h₂ (by omega) (by omega) hmiss n 1 a hA
    (by rw [Matrix.det_one]; exact one_ne_zero) ((card_le_univ _).trans hn)

theorem hitBound_eq (n : ℕ) (ε : ℝ) :
    hitBound n ε = resolution n ε ^ (11200000*(n+1)^2) := by
  unfold hitBound pivotBound
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

end Green9
