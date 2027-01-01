import Green9.PadSlice
import Green9.LineReplacement

/-!
# Approximating a padded three-input average by controlled lines

The initial truncation error is bounded in mean square. Replacing
each retained rank by its controlled pieces has a pointwise error,
which is summed over ranks before averaging.
-/

namespace Green9
open Finset
open scoped BigOperators
variable {p : ℕ} [NeZero p] {η σ : ℝ}

private theorem sum_rank_error {m n : ℕ}
    (T : ZMod p → ℂ) (U : Fin m → ZMod p → ℂ) (V : Fin m → Fin n → ZMod p → ℂ)
    (he : 0 ≤ η) (ht : (𝔼 x, ‖T x - ∑ i, U i x‖^2) ≤ η^2)
    (hu : ∀ i x, ‖U i x - ∑ j, V i j x‖ ≤ σ) :
    (𝔼 x, ‖T x - ∑ j : Fin m × Fin n, V j.1 j.2 x‖) ≤ η + (m:ℝ)*σ := by
  have hmean : (𝔼 x, ‖T x - ∑ i, U i x‖) ≤ η := by
    apply le_of_sq_le_sq _ he
    apply le_trans _ ht
    simpa only [one_mul, one_pow, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1 : ℝ))
        (fun x => ‖T x - ∑ i, U i x‖)
  refine le_trans ?_ (add_le_add hmean (le_refl ((m:ℝ)*σ)))
  rw [← Fintype.expect_const (ι := ZMod p) ((m:ℝ)*σ), ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [Fintype.sum_prod_type]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, U i x) _).trans
  apply add_le_add le_rfl
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hu i x)

theorem padded_lines (F G H : ZMod p → ℂ) (c : ZMod p → ZMod p → ℂ)
    (he : 0 < η) (he1 : η ≤ 1) (hs : 0 < σ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (hH : ∀ x, ‖H x‖ ≤ 1)
    (hc : ∀ w y, ‖c w y‖ ≤ 1) :
    ∃ (R : Fin (modes η) × Fin (rankCount η σ) → ZMod p → ZMod p)
      (d : Fin (modes η) × Fin (rankCount η σ) → ZMod p → ℂ),
      (∀ j, (graphFourfold (R j)).card ≤ rankCost η σ * p) ∧ (∀ j w, ‖d j w‖ ≤ 1) ∧
      (𝔼 x, ‖(𝔼 w, G (x+w) * (𝔼 y, (F (x+y)*H (x+y+w))*c w y)) -
        ∑ j, lineMean G (d j) (R j) x‖) ≤ η + (modes η : ℝ)*σ := by
  let f (w x : ZMod p) := F x * H (x+w)
  have hf (w x) : ‖f w x‖ ≤ 1 := by
    unfold f
    rw [norm_mul]
    exact mul_le_one₀ (hF _) (norm_nonneg _) (hH _)
  obtain ⟨r,a,ha,hl,ht⟩ := pad_rows f G c η he hf hG hc
  choose R d hR hd hu using fun i =>
    line_replacement F G H (a i) (r i) he he1 hs hF hG hH (ha i) (hl i)
  refine ⟨fun j => R j.1 j.2, fun j => d j.1 j.2, fun j => hR j.1 j.2,
    fun j => hd j.1 j.2, ?_⟩
  exact sum_rank_error
    (fun x => 𝔼 w, G (x+w) * (𝔼 y, f w (x+y)*c w y))
    (fun i => lineMean G (a i) (r i))
    (fun i j => lineMean G (d i j) (R i j)) he.le ht hu

end Green9
