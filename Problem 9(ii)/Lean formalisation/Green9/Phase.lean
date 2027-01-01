import Green9.Fourier

/-!
# Variation of a finite cyclic character

An integer residue estimate for the difference of two arguments gives
a uniform bound for their distance on the unit circle.
-/

namespace Green9

/-- Convert the simultaneous Dirichlet bound to a character bound.
The size condition ensures that the exponent has norm at most one. -/
theorem phase_variation {p L H x y r : ℕ} [NeZero p]
    (hH : 0 < H) (hL : 16 * L ≤ H)
    (hz : ∃ z : ℤ, |((x : ℤ) - y) * (r : ℤ) - z * (p : ℤ)| * (H : ℤ) ≤
      2 * L * (p : ℤ)) :
    ‖ZMod.stdAddChar ((x : ZMod p) * (r : ZMod p)) - ZMod.stdAddChar ((y : ZMod p) * (r : ZMod p))‖ ≤
      32 * (L : ℝ) / H := by
  obtain ⟨z, hz⟩ := hz
  let k := ((x : ℤ) - y) * (r : ℤ) - z * (p : ℤ)
  have hk : |(k : ℝ)| * (H : ℝ) ≤ 2 * (L : ℝ) * (p : ℝ) := by
    unfold k
    exact_mod_cast hz
  have hmod : (x : ZMod p) * r = (k : ZMod p) + (y : ZMod p) * r := by
    unfold k
    push_cast
    rw [ZMod.natCast_self]
    ring
  let u := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (p : ℂ)
  have hHp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hu : ‖u‖ ≤ 16 * (L : ℝ) / H := by
    unfold u
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_natCast, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    rw [div_le_div_iff₀ hp hHp]
    calc
      _ = 2 * Real.pi * (|(k : ℝ)| * H) := by ring
      _ ≤ 2 * 4 * (2 * (L : ℝ) * p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num)) hk
          (by positivity) (by norm_num)
      _ = _ := by ring
  have hu₁ : ‖u‖ ≤ 1 := hu.trans (div_le_one_of_le₀ (by exact_mod_cast hL) hHp.le)
  rw [hmod, AddChar.map_add_eq_mul, ← sub_one_mul, norm_mul, AddChar.norm_apply,
    mul_one, ZMod.stdAddChar_coe]
  exact (Complex.norm_exp_sub_one_le hu₁).trans
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)).trans (by
      ring_nf
      exact le_rfl))

end Green9
