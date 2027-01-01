import Green9.LocalPadding
import Green9.PaddedLines

/-!
# Local forms as combinations of controlled lines

Restrict the estimate on the padded cyclic group to a block covering at
least one sixteenth of that group. The resulting total loss includes the
factor of sixty-four from padding the two shift variables.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem interval_error (M l : ℕ) [NeZero (8*M)] (hM : 0 < M) (hlo : M ≤ 2*l)
    (hhi : l ≤ M) (F : ZMod (8*M) → ℝ) (hf : ∀ x, 0 ≤ F x) :
    (𝔼 t : Fin l, F t.val) ≤ 16 * (𝔼 x, F x) := by
  let e (t : Fin l) : ZMod (8*M) := t.val
  have he (t : Fin l) : (e t).val = t.val := ZMod.val_natCast_of_lt (by omega)
  have hinj : Function.Injective e := by
    intro i j h
    exact Fin.ext ((he i).symm.trans ((congrArg ZMod.val h).trans (he j)))
  have hs : ∑ t : Fin l, F t.val ≤ ∑ x, F x := by
    calc
      _ = ∑ x ∈ univ.image e, F x := (sum_image hinj.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin,ZMod.card,← mul_div_assoc]
  have hl : 0 < l := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm 16, mul_assoc]
  exact mul_le_mul hs (by exact_mod_cast (show 8*M ≤ 16*l by omega))
    (Nat.cast_nonneg _) (sum_nonneg fun x _ => hf x)

theorem local_lines (M : ℕ) [NeZero (8*M)] (hM : 0 < M) (T : ℕ → ℝ)
    (ht : LocalForm M T) {η σ : ℝ} (he : 0 < η) (he1 : η ≤ 1) (hs : 0 < σ) :
    ∃ (G : ZMod (8*M) → ℂ)
      (R : Fin (modes η) × Fin (rankCount η σ) → ZMod (8*M) → ZMod (8*M))
      (d : Fin (modes η) × Fin (rankCount η σ) → ZMod (8*M) → ℂ),
      (∀ x, ‖G x‖ ≤ 1) ∧
      (∀ j, (graphFourfold (R j)).card ≤ rankCost η σ * (8*M)) ∧
      (∀ j w, ‖d j w‖ ≤ 1) ∧
      ∀ l : ℕ, M ≤ 2*l → l ≤ M →
        (𝔼 t : Fin l, |T t.val - 64 * (∑ j, lineMean G (d j) (R j) t.val).re|) ≤
          1024 * (η + (modes η : ℝ)*σ) := by
  obtain ⟨F,G,H,c,hF,hG,hH,hc,hT⟩ := local_padding M hM T ht
  obtain ⟨R,d,hR,hd,herr⟩ := padded_lines F G H c he he1 hs hF hG hH hc
  refine ⟨G,R,d,hG,hR,hd,?_⟩
  intro l hlo hhi
  let E (x : ZMod (8*M)) := (𝔼 w, G (x+w) * (𝔼 y, (F (x+y)*H (x+y+w))*c w y)) -
    ∑ j, lineMean G (d j) (R j) x
  have hmean := (interval_error M l hM hlo hhi (fun x => ‖E x‖)
    (fun x => norm_nonneg _)).trans (mul_le_mul_of_nonneg_left herr (by norm_num))
  apply le_trans (b := 𝔼 t : Fin l, 64 * ‖E t.val‖)
  · apply expect_le_expect
    intro t _
    rw [hT t.val (t.isLt.trans_le hhi),← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 64)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (E t.val)) (by norm_num)
  · rw [← mul_expect]
    exact (mul_le_mul_of_nonneg_left hmean (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring)

end Green9
