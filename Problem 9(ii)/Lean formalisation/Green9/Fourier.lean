import Green9.Dual
import Mathlib.Analysis.Fourier.ZMod

/-!
# Normalized finite Fourier analysis for the real cube duals

We average over the group and use counting measure on the frequencies.
Only the transform takes complex values.
-/
namespace Green9
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset AddChar
variable {p : ℕ} [NeZero p]

def coeff (f : ZMod p → ℝ) (r : ZMod p) : ℂ :=
  𝔼 x, (f x : ℂ) * ZMod.stdAddChar (-(x*r))

theorem coeff_inversion (f : ZMod p → ℝ) (x : ZMod p) :
    (f x : ℂ) = ∑ r, coeff f r * ZMod.stdAddChar (x*r) := by
  let g : ZMod p → ℂ := fun z => ↑(f z)
  have he (r) : coeff f r = (p : ℂ)⁻¹ * ZMod.dft g r := by
    rw [coeff, Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul, ZMod.dft_apply]
    simp only [smul_eq_mul, g, mul_comm (ZMod.stdAddChar _)]
  have h := congrFun (ZMod.dft.symm_apply_apply g) x
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul, mul_sum] at h
  rw [show (f x : ℂ) = g x from rfl, ← h]
  refine sum_congr rfl fun r _ => ?_
  rw [he, mul_comm r x]
  ring

theorem coeff_inversion_conj (f : ZMod p → ℝ) (x : ZMod p) :
    (f x : ℂ) = ∑ r, conj (coeff f r) * ZMod.stdAddChar (-(x*r)) := by
  have h := congrArg (starRingEnd ℂ) (coeff_inversion f x)
  simpa only [map_sum, map_mul, Complex.conj_ofReal, map_neg_eq_conj] using h

theorem coeff_parseval (f : ZMod p → ℝ) :
    ∑ r, ‖coeff f r‖^2 = 𝔼 x, (f x)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h (r) : coeff f r * conj (coeff f r) =
      𝔼 x, (f x : ℂ) * (conj (coeff f r) * ZMod.stdAddChar (-(x*r))) := by
    conv => lhs; lhs; unfold coeff
    rw [expect_mul]
    exact expect_congr rfl fun x _ => by ring
  simp only [h, ← expect_sum_comm, ← mul_sum, ← coeff_inversion_conj, sq]

theorem coeff_mass {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ r, ‖coeff f r‖^2 ≤ 1 := by
  rw [coeff_parseval]
  apply expect_le univ_nonempty
  intro x _
  nlinarith [abs_le.mp (hf x)]

theorem norm_char (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem complex_expect_norm {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

end
end Green9
