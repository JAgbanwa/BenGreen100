import Green9.LinearPartition
import Green9.SpectralTail

/-!
# Unconditional local regularity for order-two dual functions

The large Fourier spectra of all the inputs fit in a common frequency
budget. The partition controlling those frequencies therefore works
for all the order-two dual functions at once.
-/

namespace Green9
open Finset

private theorem inverse_square_budget {S : ℝ} (hS : 128 ≤ S) :
    1 / (fineTol S / 4)^2 ≤ S^304 := by
  have hs : 0 < S := by linarith
  have ht := fineTol_pos hs
  have hτ : 1 / S^152 ≤ fineTol S / 4 := by
    calc
      _ ≤ 1 / (S^151 * 4) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [show (152 : ℕ) = 151+1 from rfl, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / S^151 / 4 := (div_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (fineTol_lower hS) (by norm_num)
  have he := (div_le_iff₀ (by positivity : 0 < S^152)).mp hτ
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show (304 : ℕ) = 152*2 from rfl, pow_mul, mul_comm, ← mul_pow]
  exact one_le_pow₀ he

/-- Order-two local splitting for the full list of tests in the budget,
with every logarithmic length exponent at least 1000. -/
theorem order_two_split {N p a q l e : ℕ} [NeZero p] {S J : ℝ}
    (he : 1000 ≤ e) (hJ : 128 ≤ J) (hjs : J ≤ S) (hl : 1 ≤ l)
    (hN : S^(2*e) ≤ Real.log (2 * (N : ℝ)))
    (hr : Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^e)
    (hq : 0 < q) (hP : progression a q l ⊆ Finset.Icc 1 N)
    (f : Fin (testBudget J) → ZMod p → ℝ) (hf : ∀ i x, |f i x| ≤ 1) :
    Split N (S^(2*e)) S (fun i => dual p 2 (f i)) (indicator p (progression a q l)) := by
  have hS := hJ.trans hjs
  have hs : 1 ≤ S := by linarith
  have ht := fineTol_pos (zero_lt_one.trans_le hs)
  let η := fineTol S / 4
  have hη : 0 < η := div_pos ht (by norm_num)
  let F := univ.biUnion (fun i => spectrum (f i) η)
  have hm : (F.card : ℝ) ≤ S^620 := by
    calc
      _ ≤ ∑ i, ((spectrum (f i) η).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := fun i => spectrum (f i) η))
      _ ≤ ∑ _i : Fin (testBudget J), S^304 :=
        sum_le_sum (fun i _ => (spectrum_card (hf i) hη).trans (inverse_square_budget hS))
      _ = (testBudget J : ℝ) * S^304 := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      _ ≤ S^298 * S^304 :=
        mul_le_mul_of_nonneg_right (budget_upper hJ hjs) (pow_nonneg (zero_le_one.trans hs) _)
      _ = S^602 := (pow_add S 298 304).symm
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  refine split_of_frequency_control he hS hl hN hr hq hP _ F hm ?_
  intro j x y hchar
  have hclose := dual2_variation (hf j) hη x y
    (fun r hr' => hchar r (mem_biUnion.mpr ⟨j, mem_univ j, hr'⟩))
  exact hclose.trans (by unfold η; linarith only [ht])

end Green9
