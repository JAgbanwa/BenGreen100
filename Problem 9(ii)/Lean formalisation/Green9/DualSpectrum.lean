import Green9.Fourier

/-!
# Fourier series for cube duals and the uniform truncation error

Expanding the last two directions gives a cubic coefficient. Its absolute
value is summable by Parseval. The same bound holds for every fixed choice
of the other directions, even after restricting the base to any set.
-/
namespace Green9
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset AddChar
variable {p : ℕ} [NeZero p] {f : ZMod p → ℝ} {η : ℝ}

def amplitude (f : ZMod p → ℝ) (r : ZMod p) : ℂ :=
  coeff f r * coeff f r * conj (coeff f r)

theorem amplitude_norm (f : ZMod p → ℝ) (r : ZMod p) :
    ‖amplitude f r‖ = ‖coeff f r‖^2 * ‖coeff f r‖ := by
  simp only [amplitude, norm_mul, RCLike.norm_conj, sq, Complex.norm_conj]

private lemma shift_coeff (f : ZMod p → ℝ) (x r : ZMod p) :
    (𝔼 k, (f (x+k) : ℂ) * ZMod.stdAddChar (-((x+k)*r))) = coeff f r :=
  Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

private theorem dual2_mode (f : ZMod p → ℝ) (x r : ZMod p) :
    (𝔼 h, 𝔼 k, (f (x+h) : ℂ) * (f (x+k) *
      (conj (coeff f r) * ZMod.stdAddChar (-((x+k+h)*r))))) =
    amplitude f r * ZMod.stdAddChar (x*r) := by
  let V (t : ZMod p) := (f (x+t) : ℂ) * ZMod.stdAddChar (-((x+t)*r))
  have eq : (𝔼 t, V t) = coeff f r := shift_coeff f x r
  calc
    _ = 𝔼 h, 𝔼 k, V h * (V k * (conj (coeff f r) * ZMod.stdAddChar (x*r))) := by
      refine expect_congr rfl fun h _ => expect_congr rfl fun k _ => ?_
      dsimp [V]
      rw [show -((x+k+h)*r) = -((x+h)*r) + -((x+k)*r) + x*r by ring,
        map_add_eq_mul, map_add_eq_mul]
      ring
    _ = _ := by
      simp only [← mul_expect, ← expect_mul, eq]
      unfold amplitude
      ring

theorem dual2_series (f : ZMod p → ℝ) (x : ZMod p) :
    (dual p 2 f x : ℂ) = ∑ r, amplitude f r * ZMod.stdAddChar (x*r) := by
  simp only [dual, mul_one, Complex.ofReal_expect, Complex.ofReal_mul]
  simp_rw [← dual2_mode, ← expect_sum_comm, ← mul_sum, ← coeff_inversion_conj, mul_expect]

theorem coeff_le_one (hf : ∀ x, |f x| ≤ 1) (r : ZMod p) : ‖coeff f r‖ ≤ 1 := by
  have hh : ‖coeff f r‖^2 ≤ 1 :=
    (single_le_sum (f := fun s => ‖coeff f s‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ r)).trans (coeff_mass hf)
  nlinarith

theorem amplitude_mass (hf : ∀ x, |f x| ≤ 1) :
    ∑ r, ‖amplitude f r‖ ≤ 1 := by
  refine le_trans (sum_le_sum fun r _ => ?_) (coeff_mass hf)
  rw [amplitude_norm]
  exact mul_le_of_le_one_right (sq_nonneg _) (coeff_le_one hf r)

/-- The significant frequencies, with the threshold applied to the
normalized Fourier coefficient before cubing it. -/
def spectrum (f : ZMod p → ℝ) (η : ℝ) : Finset (ZMod p) :=
  univ.filter (fun r => η ≤ ‖coeff f r‖)

theorem spectrum_card (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η) :
    ((spectrum f η).card : ℝ) ≤ 1 / η^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (g := fun r => ‖coeff f r‖^2) fun r hr => ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (coeff_mass hf))
  exact pow_le_pow_left₀ hη.le (mem_filter.mp hr).2 _

def partial2 (f : ZMod p → ℝ) (η : ℝ) (x : ZMod p) : ℂ :=
  ∑ r ∈ spectrum f η, amplitude f r * ZMod.stdAddChar (x*r)

theorem dual2_tail (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η) (x : ZMod p) :
    ‖(dual p 2 f x : ℂ) - partial2 f η x‖ ≤ η := by
  rw [dual2_series, partial2, ← sum_sdiff (subset_univ (spectrum f η)), add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ univ \ spectrum f η, ‖coeff f r‖^2 * η := by
      refine sum_le_sum fun r hr => ?_
      rw [norm_mul, norm_char, mul_one, amplitude_norm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact le_of_not_ge (fun hh => (mem_sdiff.mp hr).2
        (mem_filter.mpr ⟨mem_univ _, hh⟩))
    _ ≤ η := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hη.le
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
          (coeff_mass hf))

end
end Green9
