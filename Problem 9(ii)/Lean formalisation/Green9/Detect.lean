import Green9.DetectKernel
import Green9.DetectCore

/-!
# Frequency detection from failure of recurrence

If every one of the tested powers misses at least one coordinate, the
positive kernel is small at every tested point. Its diagonal contribution
forces a negative Fourier correlation. This excludes all frequencies
whose phases remain close to the identity throughout the tested range.
-/

namespace Green9
open Finset
variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι] {K N d : ℕ}

private theorem detect_size [DecidableEq ι] (hk : 100 ≤ K) :
    4 * (Fintype.card (ι → Fin (K^6+1)) : ℝ) ≤
      (K:ℝ)^(20*(Fintype.card ι+1)) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul, pow_succ, mul_comm 4]
  push_cast
  have hk' : (100:ℝ) ≤ K := by exact_mod_cast hk
  have ho : (1:ℝ) ≤ K := by linarith
  have hp : (K:ℝ)^6 + 1 ≤ (K:ℝ)^20 := by
    refine le_trans ?_ (pow_le_pow_right₀ ho (show 7 ≤ 20 by decide))
    rw [pow_succ]
    nlinarith [one_le_pow₀ (n := 6) ho]
  have h4 : 4 ≤ (K:ℝ)^20 :=
    le_trans (by linarith : 4 ≤ (K:ℝ)) (le_self_pow₀ ho (by decide))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp (Fintype.card ι)) h4 (by norm_num)
    (pow_nonneg (pow_nonneg (Nat.cast_nonneg K) 20) (Fintype.card ι))

theorem detect_frequency (a : ι → ZMod p) (hK : 100 ≤ K) (hr : Fintype.card ι ≤ K)
    (hN : 1 ≤ N)
    (hm : ∀ j ∈ range N, ∃ i, 1/(K:ℝ) < phaseErr (((j+1:ℕ):ZMod p)^d * a i)) :
    ∃ u : ι → ℤ, (∀ i, |u i| ≤ (K:ℤ)^20) ∧
      (N:ℝ) ≤ (K:ℝ)^(20*(Fintype.card ι+1)) *
        ‖∑ j ∈ range N, ZMod.stdAddChar
          (((j+1:ℕ):ZMod p)^d * ∑ i, (u i:ZMod p) * a i)‖ ∧
      1 ≤ (N:ℝ)^d * phaseErr (∑ i, (u i:ZMod p) * a i) := by
  classical
  let v (f : ι → Fin (K^6+1)) := ∑ i, ((f i).val : ZMod p) * a i
  let t (j : ℕ) := ((j+1:ℕ):ZMod p)^d
  let D := (K:ℝ)^(20*(Fintype.card ι+1))
  have hb (j) (hj : j ∈ range N) : D * ‖∑ f : ι → Fin (K^6+1),
      (Detect.mass (K^6) f : ℂ) * ZMod.stdAddChar (t j * v f)‖^2 ≤ 1 := by
    have hc := Detect.kernel_bound hK hr (fun i => t j * a i) (hm j hj)
    rw [Detect.expansion] at hc
    have he (f : ι → Fin (K^6+1)) :
        (∑ i, ((f i).val : ZMod p) * (t j * a i)) = t j * v f := by
      unfold v
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp_rw [he] at hc
    exact hc
  obtain ⟨f,g,hfg⟩ := Detect.detect hN (detect_size (ι := ι) hK)
    (Detect.mass (K^6)) Detect.mass_nonneg (Detect.mass_sum _) v t hb
  let u (i : ι) : ℤ := (f i).val - (g i).val
  have he : (∑ i, (u i:ZMod p) * a i) = v f - v g := by
    unfold u v
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
  refine ⟨u, ?_, ?_⟩
  · intro i
    have hpow : K^6 ≤ K^20 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpow' : (↑(K^6:ℕ) : ℤ) ≤ (K:ℤ)^20 := by exact_mod_cast hpow
    refine le_trans ?_ hpow'
    unfold u
    have hf := (f i).isLt
    have hg := (g i).isLt
    rw [abs_le]
    constructor <;> omega
  · rw [he]
    exact Detect.phase_large (by positivity : 0 ≤ (K:ℝ)^(20*(Fintype.card ι+1))) _ hfg

end Green9
