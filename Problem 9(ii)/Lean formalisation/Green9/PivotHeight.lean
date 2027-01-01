import Green9.PowerHits
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Size of an integer pivot and its cofactors

All matrices in the recurrence use the original number of coordinates.
Their entries are bounded by the initial Fourier cutoff at every step.
-/
namespace Green9
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}

def SmallRows (K : ℕ) (A : Matrix ι ι ℤ) : Prop :=
  ∀ i j, |A i j| ≤ (K:ℤ)^20

omit [Fintype ι] in
theorem SmallRows.update {A : Matrix ι ι ℤ} (ha : SmallRows K A)
    (j : ι) {u : ι → ℤ} (hu : ∀ i, |u i| ≤ (K:ℤ)^20) :
    SmallRows K (A.updateRow j u) := by
  intro i k
  by_cases h : i = j
  · subst i
    rw [updateRow_self]
    exact hu k
  · rw [updateRow_ne h]
    exact ha _ _

theorem SmallRows.det {A : Matrix ι ι ℤ} (ha : SmallRows K A) (hn : Fintype.card ι ≤ K) :
    A.det.natAbs ≤ K^(21 * Fintype.card ι) := by
  have hc : (Fintype.card ι).factorial ≤ K^(Fintype.card ι) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn _)
  have hp (σ : Equiv.Perm ι) :
      |(Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i| ≤ ((K:ℤ)^20)^(Fintype.card ι) := by
    have hu : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [abs_mul,hu,one_mul,Finset.abs_prod]
    simpa only [prod_const,card_univ] using
      (prod_le_prod (s := univ) (f := fun i => |A (σ i) i|) (g := fun _ => (K:ℤ)^20)
        (fun _ _ => abs_nonneg _) (fun i _ => ha (σ i) i))
  have hs : |A.det| ≤ ((Fintype.card ι).factorial:ℤ)*((K:ℤ)^20)^(Fintype.card ι) := by
    rw [det_apply']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun σ _ => hp σ))
  have hb : (K:ℕ)^(Fintype.card ι) * (K^20)^(Fintype.card ι) = K^(21*Fintype.card ι) := by
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  rw [← hb]
  rw [← Int.natCast_natAbs] at hs
  exact (show A.det.natAbs ≤ (Fintype.card ι).factorial * (K^20)^(Fintype.card ι)
    by exact_mod_cast hs).trans (Nat.mul_le_mul_right _ hc)

theorem SmallRows.cofactor {A : Matrix ι ι ℤ} (ha : SmallRows K A)
    (hk : 1 ≤ K) (hn : Fintype.card ι ≤ K) (i j : ι) :
    (A.adjugate i j).natAbs ≤ K^(21 * Fintype.card ι) := by
  rw [adjugate_apply]
  apply (ha.update _ _).det hn
  intro k
  have hu : 1 ≤ (K:ℤ)^20 := one_le_pow₀ (by exact_mod_cast hk)
  simp only [Pi.single_apply]
  split <;> simp
  omega

end Green9
