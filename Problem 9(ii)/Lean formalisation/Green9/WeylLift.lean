import Green9.WeylStep
import Green9.ManyLags

/-!
# Amplification of the common denominator
-/
namespace Green9.Weyl
open Finset
open scoped BigOperators
noncomputable section

variable {p : ℕ} [NeZero p]

theorem differencing_step {d C C' : ℕ} {a : ZMod p} {f : ℕ → ℂ}
    (hd : 1 ≤ d) (hd' : d ≤ 2) (hC : (44*C+48)*(d+1)+1 ≤ C')
    (hf : ∀ j, ‖f j‖ ≤ 1)
    (hind : ∀ h : ℕ, Inverse d C ((h:ZMod p)* ((d+1:ℕ):ZMod p)*a) (delta f h)) :
    Inverse (d+1) C' a f := by
  intro N K hN hK hs
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hk : 1 ≤ K := by linarith
  have hk₀ : 0 < K := by linarith
  have hC' : 44*C+48 ≤ C' := by
    have := Nat.le_mul_of_pos_right (44*C+48) (by omega : 0<d+1)
    omega
  by_cases hsmall : (N:ℝ) ≤ K^(44*C+48)
  · refine ⟨1,le_rfl,by simpa using one_le_pow₀ (n := C') hk,?_⟩
    rw [Nat.cast_one,one_mul]
    have hph : phaseErr a ≤ K := by
      apply (norm_sub_le _ _).trans
      rw [norm_char,norm_one]
      linarith
    calc
      _ ≤ (K^(44*C+48))^(d+1) * K :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hsmall _) hph (norm_nonneg _) (by positivity)
      _ = K^((44*C+48)*(d+1)+1) := by rw [pow_succ K ((44*C+48)*(d+1)),pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hk hC
  have hbig := (lt_of_not_ge hsmall).le
  obtain ⟨b,hb,hb',hcount⟩ := lift_lags hf hind hN hK hs
  have hk' : 2 ≤ K^(4*C+4) := hK.trans
    (by simpa using pow_le_pow_right₀ hk (by omega : 1 ≤ 4*C+4))
  have hs₁ : (K^(4*C+4))^10 ≤ (N:ℝ) := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hk (by omega : (4*C+4)*10 ≤ 44*C+48)).trans hbig
  have hs₂ : (K^(4*C+4))^10 * K^(4*C+4*d) ≤ K^(44*C+48) := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hk (by omega)
  have hs₃ : (K^(4*C+4))^10 * K^(4*C+4*d) ≤ (N:ℝ)^d :=
    (hs₂.trans hbig).trans (by simpa using pow_le_pow_right₀ hn hd)
  obtain ⟨q,hq,hq',he⟩ := many_lags ((b:ZMod p) * ((d+1:ℕ):ZMod p) * a)
    hk' (one_le_pow₀ hk) hs₃ hs₁ hcount
  refine ⟨q*b*(d+1),Nat.mul_pos (Nat.mul_pos hq hb) (Nat.succ_pos d),?_,?_⟩
  · have hdK : ((d+1:ℕ):ℝ) ≤ K^2 := by
      have hh : ((d+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show d+1 ≤ 3 by omega)
      nlinarith
    rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ (K^(4*C+4))^10 * K^(4*C) * K^2 := by gcongr
      _ = K^((4*C+4)*10+4*C+2) := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hk (by omega)
  · rw [Nat.cast_mul,Nat.cast_mul,pow_succ',mul_assoc (q:ZMod p) (b:ZMod p),
      mul_assoc (q:ZMod p)]
    exact he.trans (hs₂.trans (pow_le_pow_right₀ hk hC'))

end
end Green9.Weyl
