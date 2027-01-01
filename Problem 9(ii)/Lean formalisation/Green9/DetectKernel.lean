import Green9.DefectIteration

/-!
# A positive Fourier kernel for simultaneous recurrence

Expand one half of the kernel by the binomial theorem. Its coefficients
are probability weights on a finite box. Squaring the modulus will then
give a positive contribution from the diagonal pairs in that box.
-/

namespace Green9.Detect
noncomputable section
open Finset
variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

def kernel (m : ℕ) (b : ι → ZMod p) : ℂ :=
  ∏ i, ((ZMod.stdAddChar (b i) + 1) / 2)^m

def mass (m : ℕ) (f : ι → Fin (m+1)) : ℝ :=
  ∏ i, (m.choose (f i).val : ℝ) / 2^m

theorem mass_nonneg {m : ℕ} (f : ι → Fin (m+1)) : 0 ≤ mass m f :=
  prod_nonneg (fun _ _ => by positivity)

private theorem binomial (m : ℕ) (x : ZMod p) :
    ((ZMod.stdAddChar x + 1) / 2)^m =
    ∑ j : Fin (m+1), (↑((m.choose j.val : ℝ) / 2^m) : ℂ) *
      ZMod.stdAddChar ((j.val : ZMod p) * x) := by
  rw [div_pow, add_pow, sum_div, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, one_pow, mul_one]
  push_cast
  ring

omit [Fintype ι] in
theorem char_sum (b : ι → ZMod p) (s : Finset ι) :
    ZMod.stdAddChar (∑ i ∈ s, b i) = ∏ i ∈ s, ZMod.stdAddChar (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem expansion [DecidableEq ι] (m : ℕ) (b : ι → ZMod p) :
    kernel m b =
      ∑ f : ι → Fin (m+1), (mass m f : ℂ) *
        ZMod.stdAddChar (∑ i, ((f i).val : ZMod p) * b i) := by
  unfold kernel
  simp_rw [binomial]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun f _ => by
    rw [prod_mul_distrib, char_sum, mass, Complex.ofReal_prod]

theorem mass_sum [DecidableEq ι] (m : ℕ) :
    (∑ f : ι → Fin (m+1), mass m f) = 1 := by
  apply Complex.ofReal_injective
  have he := expansion m (fun _ : ι => (0 : ZMod 1))
  simpa only [kernel, mul_zero, sum_const_zero, AddChar.map_zero_eq_one, one_add_one_eq_two,
    div_self (by norm_num : (2 : ℂ) ≠ 0), one_pow, prod_const_one, mul_one,
    Complex.ofReal_sum, Complex.ofReal_one] using he.symm

private theorem factor (x : ZMod p) :
    ‖(ZMod.stdAddChar x + 1) / 2‖ ^ 2 = 1 - phaseErr x ^ 2 / 4 := by
  rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_add,
    phaseErr, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    AddChar.norm_apply, Complex.normSq_one]
  ring

private theorem exponential {K r : ℕ} (hk : 100 ≤ K) (hr : r ≤ K) :
    (K:ℝ)^(20*(r+1)) * Real.exp ((K:ℝ)^6 * (-(1/(K:ℝ))^2 / 4)) ≤ 1 := by
  have h : (100 : ℝ) ≤ K := by exact_mod_cast hk
  have hp : (0 : ℝ) < K := by linarith
  have hr' : (r:ℝ) ≤ K := by exact_mod_cast hr
  have hx : (K:ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le hx (20*(r+1))) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  rw [show (K:ℝ)^6 * (-(1/(K:ℝ))^2 / 4) = -(K:ℝ)^4 / 4 by field_simp; ring]
  have hsq : (10000 : ℝ) ≤ (K:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hr' hp.le,
    mul_le_mul_of_nonneg_right hsq (sq_nonneg (K:ℝ))]

theorem kernel_bound {K : ℕ} (hk : 100 ≤ K) (hr : Fintype.card ι ≤ K)
    (b : ι → ZMod p) (hm : ∃ i, 1/(K:ℝ) < phaseErr (b i)) :
    (K:ℝ)^(20*(Fintype.card ι+1)) * ‖kernel (K^6) b‖^2 ≤ 1 := by
  classical
  obtain ⟨i,hi⟩ := hm
  let F (j : ι) := ‖(ZMod.stdAddChar (b j) + 1) / 2‖^2
  have hn (j) : 0 ≤ F j := sq_nonneg _
  have hu (j) : F j ≤ 1 := by
    unfold F
    rw [factor]
    exact sub_le_self _ (by positivity)
  have he : ‖kernel (K^6) b‖^2 = ∏ j, (F j)^(K^6) := by
    unfold kernel
    rw [norm_prod, ← prod_pow]
    exact prod_congr rfl (fun j _ => by rw [norm_pow, pow_right_comm])
  rw [he, ← mul_prod_erase _ _ (mem_univ i)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (pow_nonneg (hn i) _) (prod_le_one (fun j _ => pow_nonneg (hn j) _)
      (fun j _ => pow_le_one₀ (hn j) (hu j)))) (by positivity)) ?_
  refine le_trans ?_ (exponential hk hr)
  rw [show (K:ℝ)^6 = ((K^6 : ℕ):ℝ) by push_cast; rfl, Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i) ?_ _) (by positivity)
  unfold F
  rw [factor]
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 1/K by positivity) hi.le 2]

end
end Green9.Detect
