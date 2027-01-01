import Green9.ComplexSeries

/-!
# Common Fourier expansion for a family of correlations

Each cyclic correlation has Fourier coefficients of total absolute
value at most one. Averaging the coefficients keeps that bound
independently of the size of the family.
-/
namespace Green9
open Finset
open scoped BigOperators
variable {p : ℕ} [NeZero p]

theorem correlation_expansion (A B : ZMod p → ℂ) (x : ZMod p) :
    (𝔼 y, A (x+y)*B y) = series (fun r => cCoeff A r * cCoeff B (-r)) x := by
  have hex (y : ZMod p) :
      A (x+y)*B y = ∑ r, (cCoeff A r * ZMod.stdAddChar ((x+y)*r)) * B y := by
    rw [cCoeff_inversion A, series, sum_mul]
  simp only [hex, expect_sum_comm, series]
  refine sum_congr rfl fun r _ => ?_
  rw [show cCoeff B (-r) = (𝔼 y, B y * ZMod.stdAddChar (-(y*(-r)))) from rfl]
  rw [mul_expect, expect_mul]
  apply expect_congr rfl
  intro y _
  rw [add_mul, AddChar.map_add_eq_mul, mul_neg, neg_neg]
  ring

theorem correlation_mass (A B : ZMod p → ℂ)
    (ha : ∀ x, ‖A x‖ ≤ 1) (hb : ∀ x, ‖B x‖ ≤ 1) :
    (∑ r, ‖cCoeff A r * cCoeff B (-r)‖) ≤ 1 := by
  have hm (F : ZMod p → ℂ) (h : ∀ x, ‖F x‖ ≤ 1) : ∑ r, ‖cCoeff F r‖^2 ≤ 1 := by
    rw [cCoeff_parseval]
    apply expect_le univ_nonempty
    intro x _
    exact pow_le_one₀ (norm_nonneg _) (h x)
  have hneg : ∑ r, ‖cCoeff B (-r)‖^2 ≤ 1 := by
    exact (Fintype.sum_equiv (Equiv.neg _) _ (fun r => ‖cCoeff B r‖^2)
      (fun r => by rw [Equiv.neg_apply])).le.trans (hm B hb)
  have hpoint (r) : 2 * ‖cCoeff A r * cCoeff B (-r)‖ ≤
      ‖cCoeff A r‖^2 + ‖cCoeff B (-r)‖^2 := by
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖cCoeff A r‖ - ‖cCoeff B (-r)‖)]
  have hs := sum_le_sum (s := univ) (fun r _ => hpoint r)
  rw [← mul_sum, sum_add_distrib] at hs
  linarith only [hs,hneg,hm A ha]

theorem correlation_series {κ : Type} [Fintype κ] [Nonempty κ]
    (A B : κ → ZMod p → ℂ)
    (ha : ∀ i x, ‖A i x‖ ≤ 1) (hb : ∀ i x, ‖B i x‖ ≤ 1) :
    ∃ c : ZMod p → ℂ, (∑ r, ‖c r‖) ≤ 1 ∧
      ∀ x, (𝔼 i, 𝔼 y, A i (x+y)*B i y) = series c x := by
  refine ⟨fun r => 𝔼 i, cCoeff (A i) r * cCoeff (B i) (-r),?_,?_⟩
  · apply (sum_le_sum (s := univ) (fun r _ =>
      complex_expect_norm (fun i => cCoeff (A i) r * cCoeff (B i) (-r)))).trans
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty (fun i _ => correlation_mass (A i) (B i) (ha i) (hb i))
  · intro x
    simp only [correlation_expansion, series, expect_sum_comm, expect_mul]

end Green9
