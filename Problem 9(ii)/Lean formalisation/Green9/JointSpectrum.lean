import Green9.ComplexSeries
import Green9.ParentEnergy
import Green9.ProgressionPartition
import Green9.Phase

/-! # A single partition for a list of complex Fourier series -/
namespace Green9
noncomputable section
open Finset
open scoped BigOperators
variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

def jointSpectrum (c : ι → ZMod p → ℂ) (η : ℝ) :=
  univ.biUnion (fun i => univ.filter (fun r => η ≤ ‖c i r‖))

theorem joint_card (c : ι → ZMod p → ℂ) {W η : ℝ}
    (hw : ∀ i, ∑ r, ‖c i r‖ ≤ W) (he : 0 < η) :
    ((jointSpectrum c η).card : ℝ) ≤ Fintype.card ι * (W / η) := by
  let S (i) := univ.filter (fun r => η ≤ ‖c i r‖)
  have hc (i) : ((S i).card : ℝ) ≤ W / η := by
    apply (le_div_iff₀ he).mpr
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum (g := fun r => ‖c i r‖) fun r hr => (mem_filter.mp hr).2).trans
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun r _ _ => norm_nonneg _)).trans (hw i)
  have h : (jointSpectrum c η).card ≤ ∑ i, (S i).card := card_biUnion_le
  calc
    _ ≤ ((∑ i, (S i).card : ℕ) : ℝ) := by exact_mod_cast h
    _ = ∑ i, ((S i).card : ℝ) := by simp
    _ ≤ ∑ _i : ι, W / η := sum_le_sum (fun i _ => hc i)
    _ = _ := by simp

def discard (c : ZMod p → ℂ) (η : ℝ) (r : ZMod p) :=
  if η ≤ ‖c r‖ then 0 else c r

def retain (c : ZMod p → ℂ) (η : ℝ) (r : ZMod p) :=
  if η ≤ ‖c r‖ then c r else 0

theorem series_split (c : ZMod p → ℂ) (η : ℝ) (x : ZMod p) :
    series c x = series (discard c η) x + series (retain c η) x := by
  unfold series
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  unfold discard retain
  split <;> simp

theorem discard_mean (c : ZMod p → ℂ) (P : Finset ℕ) {W η d : ℝ}
    (hw : ∑ r, ‖c r‖ ≤ W) (he : 0 < η) (hd : 0 ≤ d)
    (ht : η*W ≤ d^2 * (𝔼 x, indicator p P x)) :
    (𝔼 x, indicator p P x * ‖series (discard c η) x‖) ≤
      d * (𝔼 x, indicator p P x) := by
  apply parent_mean_of_energy _ _ _ hd
  rw [series_parseval]
  apply le_trans _ ht
  apply le_trans _ (mul_le_mul_of_nonneg_left hw he.le)
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  unfold discard
  split
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · rename_i h
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (norm_nonneg _)

theorem retain_variation (c : ι → ZMod p → ℂ) (i : ι) (x y : ZMod p)
    {W η b : ℝ} (hw : ∑ r, ‖c i r‖ ≤ W) (hb : 0 ≤ b)
    (hxy : ∀ r ∈ jointSpectrum c η, ‖ZMod.stdAddChar (x*r) - ZMod.stdAddChar (y*r)‖ ≤ b) :
    ‖series (retain (c i) η) x - series (retain (c i) η) y‖ ≤ W*b := by
  unfold series
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hb)
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  rw [← mul_sub, norm_mul]
  unfold retain
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (hxy r
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (norm_nonneg _)
  · rw [norm_zero,zero_mul]
    positivity

end
end Green9
