import Green9.PowerHits

/-! # Error accumulated on lifting a return through one pivot -/
namespace Green9
variable {p : ℕ} [NeZero p]

theorem phaseErr_integer (z : ℤ) (x : ZMod p) :
    phaseErr ((z:ZMod p)*x) ≤ (z.natAbs:ℝ) * phaseErr x := by
  rcases le_total 0 z with h|h
  · have e : (z.natAbs:ℤ) = z := by rw [Int.natCast_natAbs,abs_of_nonneg h]
    simpa only [← Int.cast_natCast (R := ZMod p) z.natAbs,e] using phaseErr_nat_mul z.natAbs x
  · have e : (z.natAbs:ℤ) = -z := by rw [Int.natCast_natAbs,abs_of_nonpos h]
    simpa only [← Int.cast_natCast (R := ZMod p) z.natAbs,e,Int.cast_neg,neg_mul,
      phaseErr_neg] using phaseErr_nat_mul z.natAbs x

theorem pivot_error {R K T t d : ℕ} {z : ℤ} {x : ZMod p}
    (hk : 0 < K) (hr : K ≤ R) (hd : 1 ≤ d) (ht : t ≤ T)
    (hz : z.natAbs ≤ R^8)
    (hx : ((↑(R^12*T) : ℝ))^d * phaseErr x ≤ R) :
    phaseErr ((t:ZMod p)^d * ((z:ZMod p) * x)) ≤ 1/(K:ℝ) := by
  have hp : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have he : 0 ≤ phaseErr x := norm_nonneg _
  have hs : phaseErr ((t:ZMod p)^d * ((z:ZMod p) * x)) ≤
      (T:ℝ)^d * ((R:ℝ)^8 * phaseErr x) := by
    have hu := phaseErr_nat_mul (t^d) ((z:ZMod p)*x)
    rw [Nat.cast_pow,Nat.cast_pow] at hu
    exact hu.trans (mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left ht d)
      ((phaseErr_integer z x).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hz) he)) (norm_nonneg _) (by positivity))
  apply hs.trans
  rw [le_div_iff₀ (by positivity : (0:ℝ) < K)]
  have he' : (R:ℝ)^12 * ((T:ℝ)^d * phaseErr x) ≤ R := by
    rw [Nat.cast_mul,Nat.cast_pow,mul_pow,mul_assoc] at hx
    apply le_trans _ hx
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ hp) (by omega)) (mul_nonneg (by positivity) he)
  have hK : (K:ℝ) ≤ R := by exact_mod_cast hr
  have hn := mul_nonneg (by positivity : 0 ≤ (T:ℝ)^d) he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by linarith)
  rw [mul_one]
  calc
    _ = ((R:ℝ)^9*K) * ((T:ℝ)^d*phaseErr x) := by ring
    _ ≤ (R:ℝ)^12 * ((T:ℝ)^d*phaseErr x) := by
      apply mul_le_mul_of_nonneg_right _ hn
      apply (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (R:ℝ)^9)).trans
      rw [← pow_succ]
      exact pow_le_pow_right₀ hp (by decide)
    _ ≤ _ := he'

end Green9
