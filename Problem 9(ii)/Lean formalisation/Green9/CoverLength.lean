import Green9.Scales

/-!
# Choosing the final integer progression length

The same choice simultaneously meets the logarithmic ratio and leaves
space for a parent cost of (S L) raised to S^c. This is a numerical
statement. It has no graph or recurrence hypotheses.
-/
namespace Green9

theorem cover_length (N l c : ℕ) {S : ℝ} (hS : 8 ≤ S) (hl : 1 ≤ l)
    (hN : S^(2*(c+2)) ≤ Real.log (2*(N:ℝ)))
    (hr : Real.log (2*(N:ℝ)) / Real.log (2*(l:ℝ)) ≤ S^(c+2)) :
    ∃ L : ℕ, 1 ≤ L ∧ S^c * Real.log (S*(L:ℝ)) ≤ Real.log (l:ℝ) ∧
      Real.log (2*(N:ℝ)) / Real.log (2*(L:ℝ)) ≤ S^(2*(c+2)) := by
  have hs : 0 < S := by linarith
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hp := Real.log_pos (by linarith : 1 < 2*(l:ℝ))
  have hr' := (div_le_iff₀ hp).mp hr
  have hsq : S^(2*(c+2)) = S^(c+2) * S^(c+2) := by
    rw [two_mul,pow_add]
  have hbig : S^(c+2) ≤ Real.log (2*(l:ℝ)) :=
    le_of_mul_le_mul_left ((hsq.symm.le.trans hN).trans hr') (by positivity)
  let t := Real.log (2*(l:ℝ)) / S^(c+2)
  have ht : 1 ≤ t := (one_le_div (by positivity)).mpr hbig
  have ht' : S^(c+2) * t = Real.log (2*(l:ℝ)) := mul_div_cancel₀ _ (by positivity)
  let L := ⌊Real.exp t⌋₊
  have hL : 1 ≤ L := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by linarith))
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hpos : (0:ℝ) < L := by linarith
  have hlo : t ≤ Real.log (2*(L:ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hu : Real.exp t < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hhi : Real.log (L:ℝ) ≤ t :=
    (Real.log_le_iff_le_exp hpos).mpr (Nat.floor_le (Real.exp_pos _).le)
  refine ⟨L,hL,?_,?_⟩
  · have hlog : Real.log (S*(L:ℝ)) ≤ (S+1)*t := by
      rw [Real.log_mul hs.ne' hpos.ne']
      nlinarith only [hhi,Real.log_le_sub_one_of_pos hs,
        mul_le_mul_of_nonneg_left ht hs.le]
    have hcoef : 2*(S+1) ≤ S^2 := by nlinarith
    have hhalf : 2 * (S^c * Real.log (S*(L:ℝ))) ≤ Real.log (2*(l:ℝ)) := by
      rw [← ht',pow_add]
      have h₂ := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ t by linarith)
      have h₃ : 2*Real.log (S*(L:ℝ)) ≤ S^2*t := by linarith only [h₂,hlog]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ S^c)
    have htwo : 2 ≤ S^(c+2) := by
      rw [pow_add]
      have hh : 1 ≤ S^c := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg S)]
    have hb := htwo.trans hbig
    rw [Real.log_mul (by norm_num) (by linarith : (l:ℝ) ≠ 0)] at hhalf hb
    linarith only [hhalf,hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · apply (div_le_iff₀ (by linarith : 0 < Real.log (2*(L:ℝ)))).mpr
    rw [hsq,mul_assoc]
    exact hr'.trans (mul_le_mul_of_nonneg_left
      (ht'.symm.le.trans (mul_le_mul_of_nonneg_left hlo (by positivity))) (by positivity))

end Green9
