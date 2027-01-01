import Green9.Counts
import Green9.Records

/-!
# The finite count gap for a record

Rescaling the indicator to have average one on [1,N] multiplies its
five-term count by the fifth power of the inverse density. For a record
of weight at least one, the diagonal still contributes strictly less
than half of the interval lower bound.
-/

namespace Green9
noncomputable section

/-- The indicator divided by its density on the interval. -/
def rescaled (N p : ℕ) [NeZero p] (A : Finset ℕ) : ZMod p → ℝ :=
  fun x => ((A.card : ℝ) / N)⁻¹ * indicator p A x

theorem rescaled_nonneg (N p : ℕ) [NeZero p] (A : Finset ℕ) (x : ZMod p) :
    0 ≤ rescaled N p A x := by
  unfold rescaled indicator
  split <;> positivity

theorem rescaled_le {N p : ℕ} [NeZero p] {c : ℝ} {A : Finset ℕ}
    (hN : 1 ≤ N) (hr : IsRecord c N A) (hw : 1 ≤ weight c N A) (x : ZMod p) :
    rescaled N p A x ≤ (Real.log (2 * (N : ℝ))) ^ c := by
  apply le_trans _ (hr.inverse_density hN hw)
  unfold rescaled
  apply mul_le_of_le_one_right (by positivity)
  unfold indicator
  split <;> norm_num

private lemma count_scale {p : ℕ} [NeZero p] (a : ℝ) (f : ZMod p → ℝ) :
    count p (fun x => a * f x) = a ^ 5 * count p f := by
  unfold count
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- For sufficiently large records with small exponent, the fourth power
of the inverse density is less than N/128. -/
private lemma inverse_fourth {N : ℕ} {c : ℝ} {A : Finset ℕ}
    (hN : 2^40 ≤ N) (hc : 0 < c) (hsmall : c ≤ 1/8)
    (hr : IsRecord c N A) (hw : 1 ≤ weight c N A) :
    ((A.card : ℝ) / N)⁻¹ ^ 4 < (N : ℝ) / 128 := by
  have hlarge : (2 : ℝ)^40 ≤ N := by exact_mod_cast hN
  have hbase : 1 ≤ 2 * (N : ℝ) := by linarith
  have hbound : ((A.card : ℝ) / N)⁻¹ ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 8) := by
    refine (hr.inverse_density (by omega) hw).trans ?_
    exact (Real.rpow_le_rpow (Real.log_nonneg hbase)
      (Real.log_le_self (by positivity)) hc.le).trans
      (Real.rpow_le_rpow_of_exponent_le hbase hsmall)
  have heighth : ((A.card : ℝ) / N)⁻¹ ^ 8 ≤ 2 * (N : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hbound 8).trans
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← pow_mul]
  change ((A.card : ℝ) / N)⁻¹ ^ 8 < ((N : ℝ) / 128) ^ 2
  apply heighth.trans_lt
  have hpos : 0 < (N : ℝ) := by linarith
  have hbig : 0 < (N : ℝ) - 32768 := by linarith
  nlinarith only [mul_pos hpos hbig]

/-- A fixed positive separation between the two normalized counts.
No model or inverse theorem is required for this finite inequality. -/
theorem record_gap {N p : ℕ} [NeZero p] {c : ℝ} {A : Finset ℕ}
    (hN : 2^40 ≤ N) (hp : 8 * N < p) (hupper : p ≤ 16 * N)
    (hc : 0 < c) (hsmall : c ≤ 1/8) (hr : IsRecord c N A)
    (hw : 1 ≤ weight c N A) :
    (1 : ℝ)/32768 < |normalizedCount p (rescaled N p A) -
      normalizedCount p (indicator p (Finset.Icc 1 N))| := by
  have hN₂ : 2 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpr : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hupper' : (p : ℝ) ≤ 16 * (N : ℝ) := by exact_mod_cast hupper
  have hsq := pow_le_pow_left₀ hpr.le hupper' 2
  have hcancel : ((A.card : ℝ) / N)⁻¹ * A.card = N := by
    calc
      _ = ((A.card : ℝ) / N)⁻¹ * (((A.card : ℝ) / N) * N) := by
        rw [div_mul_cancel₀ _ hNr.ne']
      _ = (N : ℝ) := inv_mul_cancel_left₀ (hr.density_pos (by omega)).ne' _
  have hcount : count p (rescaled N p A) < (N : ℝ)^2 / 128 := by
    unfold rescaled
    rw [count_scale, free_count hN₂ hp hr.1 hr.2.1, pow_succ, mul_assoc, hcancel]
    have h := mul_lt_mul_of_pos_right (inverse_fourth hN hc hsmall hr hw) hNr
    linarith only [h]
  have hinterval := interval_count hN₂ hp
  rw [abs_sub_comm]
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [normalizedCount, normalizedCount, ← sub_div, lt_div_iff₀ (by positivity)]
  linarith only [hsq, hcount, hinterval]

end
end Green9
