import Green9.Fourier

/-!
# Fourier series with complex coefficients
Both inversion formulas use normalized averaging on the cyclic group
and counting measure on the dual group.
-/

namespace Green9
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset AddChar
variable {p : ℕ} [NeZero p]

def series (c : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  ∑ r, c r * ZMod.stdAddChar (x*r)

def cCoeff (f : ZMod p → ℂ) (r : ZMod p) : ℂ :=
  𝔼 x, f x * ZMod.stdAddChar (-(x*r))

private theorem cCoeff_dft (f : ZMod p → ℂ) :
    cCoeff f = (p : ℂ)⁻¹ • ZMod.dft f := by
  funext r
  rw [cCoeff, Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul,
    Pi.smul_apply, ZMod.dft_apply]
  simp only [smul_eq_mul, mul_comm (ZMod.stdAddChar _)]

private theorem invDFT_series (c : ZMod p → ℂ) :
    ZMod.dft.symm c = (p : ℂ)⁻¹ • series c := by
  funext x
  rw [ZMod.invDFT_apply, Pi.smul_apply, series]
  simp only [smul_eq_mul, mul_comm _ x, mul_comm (ZMod.stdAddChar _)]

theorem cCoeff_inversion (f : ZMod p → ℂ) (x : ZMod p) :
    f x = series (cCoeff f) x := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [invDFT_series, Pi.smul_apply, smul_eq_mul, series, mul_sum] at h
  rw [cCoeff_dft, series, ← h]
  refine sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem cCoeff_series (c : ZMod p → ℂ) : cCoeff (series c) = c := by
  rw [cCoeff_dft, ← map_smul, ← invDFT_series, LinearEquiv.apply_symm_apply]

theorem cCoeff_parseval (f : ZMod p → ℂ) :
    ∑ r, ‖cCoeff f r‖^2 = 𝔼 x, ‖f x‖^2 := by
  have hi (x) : conj (f x) = ∑ r, conj (cCoeff f r) * ZMod.stdAddChar (-(x*r)) := by
    simpa only [series, map_sum, map_mul, map_neg_eq_conj]
      using congrArg (starRingEnd ℂ) (cCoeff_inversion f x)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h (r) : cCoeff f r * conj (cCoeff f r) =
      𝔼 x, f x * (conj (cCoeff f r) * ZMod.stdAddChar (-(x*r))) := by
    conv => lhs; lhs; unfold cCoeff
    rw [expect_mul]
    exact expect_congr rfl fun x _ => by ring
  simp only [h, ← expect_sum_comm, ← mul_sum, ← hi]

theorem series_parseval (c : ZMod p → ℂ) :
    (𝔼 x, ‖series c x‖^2) = ∑ r, ‖c r‖^2 := by
  rw [← cCoeff_parseval, cCoeff_series]

end
end Green9
