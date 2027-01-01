import Green9.CoverLength

/-!
# Three successive integer lengths

Each subdivision at scale x is allowed to require a parent of length
(S x)^(S^c). The estimates use logarithms to avoid any loss from
rounding lengths in different directions.
-/
namespace Green9

theorem next_length {S : ℝ} (hS : 8 ≤ S) (c x : ℕ) (hx : 1 ≤ x) :
    ∃ y : ℕ, 1 ≤ y ∧
      S^c * Real.log (S*(x:ℝ)) ≤ Real.log (y:ℝ) ∧
      Real.log (S*(y:ℝ)) ≤ S^(c+1) * Real.log (S*(x:ℝ)) := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := by linarith
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hu : S ≤ S*(x:ℝ) := le_mul_of_one_le_right hs'.le hx'
  let t := S^c * Real.log (S*(x:ℝ))
  have hl := Real.log_nonneg (hs.trans hu)
  have hc : 1 ≤ S^c := one_le_pow₀ hs
  have ht : 0 ≤ t := mul_nonneg (by positivity) hl
  let y := ⌈Real.exp t⌉₊
  have hy : 0 < y := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  refine ⟨y,hy,(Real.le_log_iff_exp_le hy').mpr (Nat.le_ceil _),?_⟩
  have hh : (y:ℝ) ≤ 2*Real.exp t := by
    have hh' : (y:ℝ) < Real.exp t + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith only [hh',Real.one_le_exp_iff.mpr ht]
  have h := Real.log_le_log hy' hh
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
  have hu' := Real.log_le_log hs' hu
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ S)
  have h₃ : Real.log (S*(x:ℝ)) ≤ t := le_mul_of_one_le_left hl hc
  rw [Real.log_mul hs'.ne' hy'.ne',pow_succ',mul_assoc]
  change _ ≤ S * t
  linarith only [h,hu',h₂,h₃,mul_le_mul_of_nonneg_right hS ht,ht]

theorem three_scales (N l c : ℕ) {S : ℝ} (hS : 8 ≤ S) (hl : 1 ≤ l)
    (hN : S^(2*(3*(c+1)+2)) ≤ Real.log (2*(N:ℝ)))
    (hr : Real.log (2*(N:ℝ)) / Real.log (2*(l:ℝ)) ≤ S^(3*(c+1)+2)) :
    ∃ a b L : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ L ∧
      S^c * Real.log (S*(a:ℝ)) ≤ Real.log (l:ℝ) ∧
      S^c * Real.log (S*(b:ℝ)) ≤ Real.log (a:ℝ) ∧
      S^c * Real.log (S*(L:ℝ)) ≤ Real.log (b:ℝ) ∧
      Real.log (2*(N:ℝ)) / Real.log (2*(L:ℝ)) ≤ S^(2*(3*(c+1)+2)) := by
  obtain ⟨L,hL,hcost,hgoal⟩ := cover_length N l (3*(c+1)) hS hl hN hr
  obtain ⟨b,hb,hb',hb''⟩ := next_length hS c L hL
  obtain ⟨a,ha,ha',ha''⟩ := next_length hS c b hb
  refine ⟨a,b,L,ha,hb,hL,?_,ha',hb',hgoal⟩
  have hs : 0 < S := by linarith
  have hx : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hu : 0 ≤ Real.log (S*(L:ℝ)) :=
    Real.log_nonneg ((by linarith : 1 ≤ S).trans (le_mul_of_one_le_right hs.le hx))
  apply le_trans _ hcost
  apply (mul_le_mul_of_nonneg_left ha'' (by positivity : 0 ≤ S^c)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb'' (by positivity : 0 ≤ S^(c+1))) (by positivity : 0 ≤ S^c)).trans
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hu

end Green9
