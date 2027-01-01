import Green9.WeylLags
import Green9.WeylDenominator
import Green9.Fourier

/-!
# Lifting a Weyl inverse estimate through a finite difference

The inverse estimate on shorter sums may return a different denominator
for each lag. Pigeonholing selects a single denominator on a dense set.
-/
namespace Green9.Weyl
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

variable {p : ℕ} [NeZero p]

def Inverse (d C : ℕ) (a : ZMod p) (f : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (K : ℝ), 0 < N → 2 ≤ K → (N:ℝ) ≤ K * ‖∑ j ∈ range N, f j‖ →
    ∃ b : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ K^C ∧ (N:ℝ)^d * phaseErr ((b:ZMod p)*a) ≤ K^C

def delta (f : ℕ → ℂ) (h j : ℕ) := f (j+h) * conj (f j)

lemma lift_lags {d C N : ℕ} {a : ZMod p} {f : ℕ → ℂ} {K : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ 1)
    (hind : ∀ h : ℕ, Inverse d C ((h:ZMod p)* ((d+1:ℕ):ZMod p)*a) (delta f h))
    (hN : 0 < N) (hK : 2 ≤ K) (hs : (N:ℝ) ≤ K * ‖∑ j ∈ range N, f j‖) :
    ∃ b : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ K^(4*C) ∧ (N:ℝ) ≤ K^(4*C+4) *
      (((range N).filter (fun j : ℕ => (N:ℝ)^d *
        phaseErr ((j:ZMod p) * ((b:ZMod p)* ((d+1:ℕ):ZMod p)*a)) ≤ K^(4*C+4*d))).card:ℝ) := by
  have hk : 1 ≤ K := by linarith
  have hk₀ : 0 < K := by linarith
  have h4 : 2 ≤ K^4 := hK.trans (by simpa using pow_le_pow_right₀ hk (by decide : 1 ≤ 4))
  rw [pow_add K (4*C) 4]
  refine shared_denominator (goodLags f N K) (fun b => (range N).filter
    (fun j : ℕ => (N:ℝ)^d * phaseErr ((j:ZMod p) * ((b:ZMod p)* ((d+1:ℕ):ZMod p)*a)) ≤ K^(4*C+4*d)))
    (one_le_pow₀ hk) (by positivity) (goodLags_card hf hN hK hs) ?_
  intro j hj
  obtain ⟨hj,hl⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hj
  have hl' : (N:ℝ) ≤ K^4*((N-j:ℕ):ℝ) :=
    hl.trans (mul_le_mul_of_nonneg_left (lag_bound hf N j) (by positivity))
  obtain ⟨b,hb,hb',herr⟩ := hind j (N-j) (K^4) (by omega) h4
    ((Nat.cast_le.mpr (Nat.sub_le N j)).trans hl)
  refine ⟨b,hb,by rwa [pow_mul],mem_filter.mpr ⟨hj,?_⟩⟩
  rw [show (j:ZMod p) * ((b:ZMod p)* ((d+1:ℕ):ZMod p)*a) =
      (b:ZMod p) * ((j:ZMod p)* ((d+1:ℕ):ZMod p)*a) by ring]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hl' d)
    (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  apply (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ (K^4)^d)).trans_eq
  rw [pow_add,pow_mul,pow_mul,mul_comm]

end
end Green9.Weyl
