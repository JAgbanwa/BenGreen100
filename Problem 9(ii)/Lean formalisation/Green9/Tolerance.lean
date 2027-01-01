import Green9.Regularity

/-!
# Error budgets at successive squared scales

The finer tolerance allows a loss proportional to the next scale.
Both adjacent errors and the remaining budget there fit within the
current budget.
-/

namespace Green9
noncomputable section

def fineTol (J : ℝ) : ℝ := tol J / (256 * J^2)

theorem fineTol_pos {J : ℝ} (h : 0 < J) : 0 < fineTol J :=
  div_pos (tol_pos h) (by positivity)

private lemma fineTol_cancel {J : ℝ} (h : 0 < J) :
    (256 * J^2) * fineTol J = tol J := by
  unfold fineTol
  exact mul_div_cancel₀ _ (by positivity)

private lemma tol_square_half {J : ℝ} (h : 2 ≤ J) : tol (J^2) ≤ tol J / 2 := by
  have hj : 0 < J := by linarith
  have hj' : J ≤ J^2 := by nlinarith
  have hpow : 2 * (4 * J)^15 ≤ (4 * J^2)^15 := by
    calc
      _ ≤ (2 : ℝ)^15 * (4 * J)^15 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 * (4 * J))^15 := (mul_pow _ _ _).symm
      _ ≤ (4 * J^2)^15 := pow_le_pow_left₀ (by positivity) (by nlinarith) _
  unfold tol
  rw [div_div]
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith only [hpow])

theorem fineTol_end {J : ℝ} (h : 2 ≤ J) :
    (2 * J^2) * fineTol J ≤ tol J / 16 := by
  have hj : 0 < J := by linarith
  linarith only [fineTol_cancel hj, tol_pos hj]

theorem fineTol_shrink {J : ℝ} (h : 2 ≤ J) :
    2 * fineTol (J^2) ≤ fineTol J := by
  have hj : 0 < J := by linarith
  have hpow : J^2 * 2 ≤ (J^2)^2 := by
    rw [sq (J^2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  unfold fineTol
  rw [div_div]
  exact div_le_div₀ (tol_pos hj).le (by linarith [tol_square_half h, tol_pos hj])
    (by positivity) (by linarith only [hpow])

theorem fineTol_step {J : ℝ} (h : 2 ≤ J) :
    tol (J^2) / 16 + (4 * J^2) * (fineTol J + fineTol (J^2)) ≤ tol J / 16 := by
  have hj : 0 < J := by linarith
  have hs := mul_le_mul_of_nonneg_left (fineTol_shrink h) (sq_nonneg J)
  linarith only [hs, fineTol_cancel hj, tol_square_half h, tol_pos hj]

end
end Green9
