import Green9.Pieces

/-!
# Size and accuracy of the common list of graph terms

The two successive extractions lose a factor of 1024 and the fourth
power of the spectral threshold. Including the rounding in the number
of pieces still leaves room for the entire test family.
-/
namespace Green9

private theorem div_cost {S x y : ℝ} {a b : ℕ} (hS : 0 < S)
    (hx : 1 / S^a ≤ x) (hy0 : 0 < y) (hy : y ≤ S^b) :
    1 / S^(a+b) ≤ x / y := by
  rw [pow_add, ← div_div]
  exact (div_le_div_of_nonneg_left (by positivity) hy0 hy).trans
    (div_le_div_of_nonneg_right hx hy0.le)

theorem pieceError_lower {S : ℝ} (hS : 128 ≤ S) : 1 / S^474 ≤ pieceError S := by
  have hs : 0 < S := by linarith
  have hw : 0 < width S := Nat.succ_pos _
  have hden : 4 * (width S : ℝ) ≤ S^323 :=
    (mul_le_mul (by linarith : 4 ≤ S) (width_upper hS)
      (Nat.cast_nonneg _) hs.le).trans_eq (pow_succ' S 322).symm
  exact div_cost hs (fineTol_lower hS) (by positivity) hden

theorem cutoff_lower {S : ℝ} (hS : 128 ≤ S) :
    1 / S^1084 ≤ cutoff (fineTol S / 4) (pieceError S) := by
  have hs : 0 < S := by linarith
  have hη : 1 / S^152 ≤ fineTol S / 4 :=
    div_cost hs (fineTol_lower hS) (by norm_num) (show 4 ≤ S^1 by rw [pow_one]; linarith)
  have hprod : 1 / S^1082 ≤ (fineTol S / 4)^4 * pieceError S := by
    calc
      _ = (1 / S^152)^4 * (1 / S^474) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_div_comm, one_mul, ← pow_add]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hη 4)
        (pieceError_lower hS) (by positivity) (by positivity)
  have hden : (1024 : ℝ) ≤ S^2 := (by norm_num : (1024 : ℝ) ≤ 128^2).trans
    (pow_le_pow_left₀ (by norm_num) hS 2)
  have hform (η δ : ℝ) : cutoff η δ = η^4 * δ / 1024 := by
    unfold cutoff retained
    ring
  rw [hform]
  exact div_cost hs hprod (by norm_num) hden

theorem pieceCount_upper {S : ℝ} (hS : 128 ≤ S) :
    (pieceCount (fineTol S / 4) (pieceError S) : ℝ) ≤ S^1085 := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hc := cutoff_lower hS
  have hc' : 0 < cutoff (fineTol S / 4) (pieceError S) :=
    lt_of_lt_of_le (by positivity) hc
  have hcap : 1 / cutoff (fineTol S / 4) (pieceError S) ≤ S^1084 := by
    refine (one_div_le_one_div_of_le (by positivity) hc).trans_eq ?_
    rw [one_div_one_div]
  unfold pieceCount
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ S^1084 + 1 := add_le_add ((Nat.floor_le (by positivity)).trans hcap) le_rfl
    _ ≤ 2 * S^1084 := by linarith only [one_le_pow₀ hs (n := 1084)]
    _ ≤ S * S^1084 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = S^1085 := (pow_succ' S 1084).symm

theorem term_count_bound {S : ℝ} (hS : 128 ≤ S) :
    (Fintype.card (TermIndex S) : ℝ) ≤ S^1407 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul (width_upper hS) (pieceCount_upper hS) (by positivity)
    (by positivity)).trans_eq (pow_add S 322 1085).symm

theorem term_list_bound {J S : ℝ} (hJ : 128 ≤ J) (hs : J ≤ S) :
    (testBudget J : ℝ) * (Fintype.card (TermIndex S) : ℝ) ≤ S^2000 := by
  have hS := hJ.trans hs
  calc
    _ ≤ S^298 * S^1407 := mul_le_mul (budget_upper hJ hs) (term_count_bound hS)
      (by positivity) (by positivity)
    _ = S^1705 := (pow_add S 298 1407).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem term_error_bound {S : ℝ} (hS : 128 ≤ S) :
    1 / S^2000 ≤ fineTol S / (2 * Fintype.card (TermIndex S)) := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have ht := term_count_pos S
  have hden : 2 * (Fintype.card (TermIndex S) : ℝ) ≤ S^1408 :=
    (mul_le_mul (by linarith : 2 ≤ S) (term_count_bound hS)
      (Nat.cast_nonneg _) hs'.le).trans_eq (pow_succ' S 1407).symm
  exact (one_div_le_one_div_of_le (by positivity : 0 < S^(151+1408 : ℕ))
    (pow_le_pow_right₀ hs (by decide : 151+1408 ≤ 2000))).trans
      (div_cost hs' (fineTol_lower hS) (by positivity) hden)

end Green9
