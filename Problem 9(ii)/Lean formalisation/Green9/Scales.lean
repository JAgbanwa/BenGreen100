import Green9.Extremal

/-!
# Choosing the exponent and the record length

The exponent first absorbs the polynomial loss in the scale, and the
length of the record is chosen only after that exponent has been fixed.
-/

namespace Green9

/-- Choose a positive exponent satisfying all three upper bounds. -/
theorem choose_exponent {K ε : ℝ} (hK : 128 ≤ K) (hε : 0 < ε) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/8 ∧ c * (d : ℝ) ≤ 1 ∧ (K^d)^c - 1 ≤ ε := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hbase : 1 < K ^ d := one_lt_pow₀ (by linarith) (by omega)
  have hlog : 0 < Real.log (K ^ d) := Real.log_pos hbase
  have ht : 0 < Real.log (ε + 1) := Real.log_pos (by linarith)
  let t := Real.log (ε + 1) / Real.log (K ^ d)
  let c := min (1/8 : ℝ) (min (1 / (d : ℝ)) t)
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (div_pos ht hlog))
  have hct : c ≤ min (1 / (d : ℝ)) t := min_le_right _ _
  refine ⟨c, hc, min_le_left _ _, (le_div_iff₀ hd').mp (hct.trans (min_le_left _ _)), ?_⟩
  have hmul : c * Real.log (K ^ d) ≤ Real.log (ε + 1) :=
    (le_div_iff₀ hlog).mp (hct.trans (min_le_right _ _))
  rw [sub_le_iff_le_add, Real.rpow_def_of_pos (zero_lt_one.trans hbase), mul_comm _ c]
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by linarith))

/-- Failure of the bound gives a record whose logarithmic length exceeds
the required polynomial in K. -/
theorem large_records {K : ℝ} (hK : 128 ≤ K) (d : ℕ) {c : ℝ} (hc : 0 < c)
    (hfail : ¬Problem9ii) :
    ∃ N : ℕ, 2^40 ≤ N ∧ K^d ≤ Real.log (2 * (N : ℝ)) ∧
      ∃ A : Finset ℕ, IsRecord c N A ∧ 1 ≤ weight c N A := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (K ^ d) + K)
  obtain ⟨N, hN, _, hA⟩ := records_of_failure hfail hc (max (2^40) M)
  obtain ⟨hlarge, hMN⟩ := max_le_iff.mp hN
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨N, hlarge, ?_, hA⟩
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  linarith

/-- Raising the allowed scale to its cost exponent stays within L. -/
theorem budget_bound {L c J : ℝ} {d : ℕ} (hL : 1 ≤ L) (hd : c * (d : ℝ) ≤ 1)
    (hj : 0 ≤ J) (hle : J ≤ L^c) : J^d ≤ L := by
  have hL' := zero_le_one.trans hL
  calc
    J^d ≤ (L^c)^d := pow_le_pow_left₀ hj hle d
    _ = L ^ (c * (d : ℝ)) := (Real.rpow_mul_natCast hL' c d).symm
    _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hd
    _ = L := Real.rpow_one _

/-- Raising a polynomial in J to the chosen exponent costs at most J. -/
theorem local_growth {J c : ℝ} {d : ℕ} (hJ : 1 ≤ J) (hd : c * (d : ℝ) ≤ 1) :
    (J^d)^c ≤ J := by
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hJ), mul_comm (d : ℝ) c]
  exact (Real.rpow_le_rpow_of_exponent_le hJ hd).trans_eq (Real.rpow_one _)

end Green9
