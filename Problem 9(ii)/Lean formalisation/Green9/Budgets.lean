import Green9.Local

/-!
# Numerical budgets and the two subdivision lengths

The tolerance is a reciprocal monomial. The lower bound on the parent
length lets us take a long child interval of length L and use precision
H = L² in simultaneous Dirichlet approximation.
-/

namespace Green9

private lemma tol_formula (S : ℝ) :
    tol S = 1 / (4^16 * S^143) := by
  rw [tol, div_pow, one_pow, div_div]
  congr 1
  ring

theorem fineTol_lower {S : ℝ} (h : 128 ≤ S) : 1 / S^151 ≤ fineTol S := by
  have hs : 0 < S := by linarith
  have hc : (4 : ℝ)^16 * 256 ≤ S^6 :=
    le_trans (by norm_num : (4 : ℝ)^16 * 256 ≤ 128^6)
      (pow_le_pow_left₀ (by norm_num) h 6)
  rw [fineTol, tol_formula, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ = ((4 : ℝ)^16 * 256) * S^145 := by ring
    _ ≤ S^6 * S^145 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = S^151 := (pow_add S 6 145).symm

theorem fineTol_upper {S : ℝ} (h : 128 ≤ S) : fineTol S ≤ 1 := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  rw [fineTol, tol_formula, div_div]
  apply div_le_one_of_le₀ _ (by positivity)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs))

theorem budget_upper {J S : ℝ} (hj : 128 ≤ J) (hs : J ≤ S) :
    (testBudget J : ℝ) ≤ S^298 := by
  have hj₁ : 1 ≤ J := by linarith
  have hj₀ := zero_le_one.trans hj₁
  have hc : ((4 : ℝ)^16)^2 + 1 ≤ J^10 :=
    le_trans (by norm_num : ((4 : ℝ)^16)^2 + 1 ≤ 128^10)
      (pow_le_pow_left₀ (by norm_num) hj 10)
  have he : J^2 / (tol J)^2 = ((4 : ℝ)^16)^2 * J^288 := by
    rw [tol_formula, div_pow, one_pow, div_div_eq_mul_div, div_one]
    ring
  unfold testBudget
  rw [Nat.cast_add, Nat.cast_one, he]
  calc
    _ ≤ ((4 : ℝ)^16)^2 * J^288 + 1 :=
      add_le_add (Nat.floor_le (by positivity)) le_rfl
    _ ≤ (((4 : ℝ)^16)^2 + 1) * J^288 := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (one_le_pow₀ hj₁)
    _ ≤ J^10 * J^288 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = J^298 := (pow_add J 10 288).symm
    _ ≤ S^298 := pow_le_pow_left₀ hj₀ hs _

private lemma coefficient_bound {S : ℝ} {M : ℕ} (hS : 128 ≤ S)
    (hm : (M : ℝ) ≤ S^620) : (2 * (M : ℝ) + 1) * 2 ≤ S^800 := by
  have hs : 1 ≤ S := by linarith
  have hp : 1 ≤ S^620 := one_le_pow₀ hs
  calc
    _ ≤ 6 * S^620 := by linarith only [hm, hp]
    _ ≤ S * S^620 := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hp)
    _ = S^621 := (pow_succ' S 620).symm
    _ ≤ S^800 := pow_le_pow_right₀ hs (by decide)

private lemma subdivision_size {S t : ℝ} {l L M : ℕ} (hS : 128 ≤ S)
    (hl : 1 ≤ l) (hL : 0 < L) (ht : 0 ≤ t) (hlog : 2 ≤ Real.log (2 * (l : ℝ)))
    (htprod : S^800 * t = Real.log (2 * (l : ℝ)))
    (hfloor : (L : ℝ) ≤ Real.exp t) (hm : (M : ℝ) ≤ S^620) :
    (L^2)^M * L ≤ l := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlogL := (Real.log_le_iff_le_exp hL').mpr hfloor
  have hstep := mul_le_mul_of_nonneg_right (coefficient_bound hS hm) ht
  rw [htprod, Real.log_mul (by norm_num) hl'.ne'] at hstep
  rw [Real.log_mul (by norm_num) hl'.ne'] at hlog
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hbound : (2 * (M : ℝ) + 1) * t ≤ Real.log l := by
    linarith only [hstep, hlog, htwo]
  suffices hh : ((L : ℝ)^2)^M * L ≤ l by exact_mod_cast hh
  apply (Real.log_le_log_iff (by positivity) hl').mp
  rw [Real.log_mul (by positivity) hL'.ne', Real.log_pow, Real.log_pow]
  calc
    _ = (2 * (M : ℝ) + 1) * Real.log L := by push_cast; ring
    _ ≤ (2 * (M : ℝ) + 1) * t := mul_le_mul_of_nonneg_left hlogL (by positivity)
    _ ≤ Real.log l := hbound

/-- Uniform version allowing any length-loss exponent e ≥ 1000. -/
theorem local_lengths_general {N l M e : ℕ} {S : ℝ} (he : 1000 ≤ e)
    (hS : 128 ≤ S) (hl : 1 ≤ l) (hN : S^(2*e) ≤ Real.log (2 * (N : ℝ)))
    (hr : Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^e)
    (hm : (M : ℝ) ≤ S^620) :
    ∃ L H : ℕ, 0 < L ∧ 0 < H ∧ H^M * L ≤ l ∧
      128 * (L : ℝ) ≤ fineTol S * H ∧
      Real.log (2 * (N : ℝ)) / Real.log (2 * (L : ℝ)) ≤ S^(2*e) := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 < Real.log (2 * (l : ℝ)) := Real.log_pos (by linarith only [hl'])
  have hratio := (div_le_iff₀ hlog).mp hr
  have hparent : S^e ≤ Real.log (2 * (l : ℝ)) := by
    apply le_of_mul_le_mul_left _ (pow_pos hs' e)
    rw [← pow_add, ← two_mul]
    exact hN.trans hratio
  let t := Real.log (2 * (l : ℝ)) / S^800
  have htprod : S^800 * t = Real.log (2 * (l : ℝ)) := mul_div_cancel₀ _ (by positivity)
  have ht : S^200 ≤ t := by
    apply le_of_mul_le_mul_left _ (pow_pos hs' 800)
    rw [htprod, ← pow_add]
    exact (pow_le_pow_right₀ hs he).trans hparent
  have ht' : 0 ≤ t := (pow_nonneg hs'.le 200).trans ht
  let L : ℕ := ⌊Real.exp t⌋₊
  have hfloor : (L : ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos _).le
  have hu : Real.exp t < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLt : t ≤ (L : ℝ) := by linarith only [Real.add_one_le_exp t, hu]
  have hLbig : S ≤ (L : ℝ) := calc
    _ = S^1 := (pow_one S).symm
    _ ≤ S^200 := pow_le_pow_right₀ hs (by decide)
    _ ≤ t := ht
    _ ≤ (L : ℝ) := hLt
  have hL₁ := hs.trans hLbig
  have hL : 0 < L := by exact_mod_cast (hs'.trans_le hLbig)
  have hlog₂ : 2 ≤ Real.log (2 * (l : ℝ)) := by
    calc
      _ ≤ S := by linarith only [hS]
      _ = S^1 := (pow_one S).symm
      _ ≤ S^e := pow_le_pow_right₀ hs (by omega)
      _ ≤ _ := hparent
  refine ⟨L, L^2, hL, by positivity,
    subdivision_size hS hl hL ht' hlog₂ htprod hfloor hm, ?_, ?_⟩
  · have hsize : 128 * S^151 ≤ (L : ℝ) := calc
      _ ≤ S * S^151 := mul_le_mul_of_nonneg_right (by linarith only [hS]) (by positivity)
      _ = S^152 := (pow_succ' S 151).symm
      _ ≤ S^200 := pow_le_pow_right₀ hs (by decide)
      _ ≤ _ := ht.trans hLt
    have hfactor : 128 ≤ fineTol S * L := by
      calc
        _ ≤ (L : ℝ) / S^151 := (le_div_iff₀ (by positivity)).mpr hsize
        _ = 1 / S^151 * L := by rw [div_mul_eq_mul_div, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (fineTol_lower hS) (by positivity)
    rw [Nat.cast_pow, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfactor (by positivity)
  · have hlogL : 0 < Real.log (2 * (L : ℝ)) := Real.log_pos (by linarith only [hL₁])
    have htL : t ≤ Real.log (2 * (L : ℝ)) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hu, hL₁])
    apply (div_le_iff₀ hlogL).mpr
    calc
      _ ≤ S^e * Real.log (2 * (l : ℝ)) := hratio
      _ = S^(e+800) * t := by rw [pow_add, mul_assoc, htprod]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hs (by omega)) htL ht' (by positivity)

theorem local_lengths {N l M : ℕ} {S : ℝ} (hS : 128 ≤ S) (hl : 1 ≤ l)
    (hN : S^(2*1000) ≤ Real.log (2 * (N : ℝ)))
    (hr : Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^1000)
    (hm : (M : ℝ) ≤ S^620) :
    ∃ L H : ℕ, 0 < L ∧ 0 < H ∧ H^M * L ≤ l ∧
      128 * (L : ℝ) ≤ fineTol S * H ∧
      Real.log (2 * (N : ℝ)) / Real.log (2 * (L : ℝ)) ≤ S^(2*1000) :=
  local_lengths_general (e := 1000) le_rfl hS hl hN hr hm

end Green9
