import Green9.Pieces

/-!
# Polynomial costs for successive row and column selections

At scale S the spectral threshold costs at most 152 powers of S. One
selection costs another 305 powers in the retained fraction. All estimates
below are uniform in the size of the cyclic group.
-/

namespace Green9

private theorem threshold_lower {S : ℝ} (hS : 128 ≤ S) :
    1 / S^152 ≤ fineTol S / 4 := by
  have hs : 0 < S := by linarith
  calc
    _ ≤ 1 / (S^151 * 4) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (152 : ℕ) = 151+1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / S^151 / 4 := (div_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right (fineTol_lower hS) (by norm_num)

private theorem error_lower {S : ℝ} (hS : 128 ≤ S) :
    1 / S^474 ≤ pieceError S := by
  have hs : 0 < S := by linarith
  have hw : 0 < (width S : ℝ) := by exact_mod_cast (Nat.succ_pos _ : 0 < width S)
  calc
    _ = 1 / S^152 / S^322 := by rw [div_div, ← pow_add]
    _ ≤ 1 / S^152 / width S :=
      div_le_div_of_nonneg_left (by positivity) hw (width_upper hS)
    _ ≤ fineTol S / 4 / width S := div_le_div_of_nonneg_right (threshold_lower hS) hw.le
    _ = _ := by rw [pieceError, div_div]

private theorem retained_lower {S η δ : ℝ} {j : ℕ} (hS : 128 ≤ S)
    (hη : 1 / S^152 ≤ η) (hδ : 1 / S^j ≤ δ) :
    1 / S^(152*2+j+1) ≤ retained η δ := by
  have hs : 0 < S := by linarith
  calc
    _ = (1 / S^152)^2 * (1 / S^j) / S := by
      rw [div_pow, one_pow, div_mul_div_comm, one_mul, div_div, ← pow_mul,
        ← pow_add, ← pow_succ]
    _ ≤ (1 / S^152)^2 * (1 / S^j) / 16 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hη 2) hδ (by positivity) (sq_nonneg _))
      (by norm_num)

private theorem slice_cost_bound {S η δ : ℝ} (hS : 128 ≤ S)
    (hη : 1 / S^152 ≤ η) (hδ : 1 / S^779 ≤ δ) :
    sliceCost η δ ≤ S^17000 := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hd : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  unfold sliceCost
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ S^13 := (by norm_num : (2 : ℝ)^90 ≤ 128^13).trans
      (pow_le_pow_left₀ (by norm_num) hS 13)
    _ ≤ S^17000 * ((1 / S^152)^70 * (1 / S^779)^7) := by
      rw [div_pow, div_pow, one_pow, one_pow, div_mul_div_comm, one_mul,
        ← pow_mul, ← pow_mul, ← pow_add, mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← pow_add]
      exact pow_le_pow_right₀ hs (by decide)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hη 70)
        (pow_le_pow_left₀ (by positivity) hδ 7) (by positivity) (by positivity))
      (by positivity)

/-- The density of one extracted piece and the two slice sumset budgets. -/
theorem piece_costs {S : ℝ} (hS : 128 ≤ S) :
    1 / S^1100 ≤ cutoff (fineTol S / 4) (pieceError S) ∧
    sliceCost (fineTol S / 4) (pieceError S) ≤ S^17000 ∧
    sliceCost (fineTol S / 4) (retained (fineTol S / 4) (pieceError S)) ≤ S^17000 := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hη := threshold_lower hS
  have hδ := error_lower hS
  have h₁ : 1 / S^779 ≤ retained (fineTol S / 4) (pieceError S) :=
    retained_lower hS hη hδ
  have h₂ : 1 / S^1084 ≤ retained (fineTol S / 4) (retained (fineTol S / 4) (pieceError S)) :=
    retained_lower hS hη h₁
  refine ⟨?_, slice_cost_bound hS hη ?_, slice_cost_bound hS hη h₁⟩
  · calc
      _ ≤ 1 / S^(1084+1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs (by decide))
      _ = 1 / S^1084 / S := by rw [div_div, ← pow_succ]
      _ ≤ 1 / S^1084 / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right h₂ (by norm_num)
  · exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hs (by decide : (474 : ℕ) ≤ 779))).trans hδ

end Green9
