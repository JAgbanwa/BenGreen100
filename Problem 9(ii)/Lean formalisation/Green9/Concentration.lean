import Green9.DefectIteration

/-!
# Concentration from estimates in the two coordinates

Compare W(a,k) to W(b,l) through W(b,k), using the transposed function
to move in the second coordinate. The two comparisons and two possible
mismatches are counted over all four independent indices. Averaging over
the final pair then gives one centre for the whole matrix.
-/

namespace Green9
noncomputable section
open Finset
variable {p : ℕ} [NeZero p]

def phaseBad (W : ZMod p → ZMod p → ZMod p) (d : ℝ) (a b : ZMod p) :=
  univ.filter (fun k : ZMod p => d < phaseErr (W a k - W b k))

def clusterBad (W : ZMod p → ZMod p → ZMod p) (d : ℝ) (b : ZMod p) :=
  univ.filter (fun z : ZMod p × ZMod p => d < phaseErr (W z.1 z.2 - b))

private theorem triangle_count (W W' : ZMod p → ZMod p → ZMod p) (d : ℝ)
    (a b k l : ZMod p) :
    (if d+d < phaseErr (W a k - W b l) then 1 else 0 : ℕ) ≤
      (if d < phaseErr (W a k - W b k) then 1 else 0) +
      (if d < phaseErr (W' k b - W' l b) then 1 else 0) +
      (if W b k ≠ W' k b then 1 else 0) + (if W b l ≠ W' l b then 1 else 0) := by
  have hunit : (if d+d < phaseErr (W a k - W b l) then 1 else 0 : ℕ) ≤ 1 := by
    split <;> omega
  by_cases hk : W b k = W' k b
  · by_cases hl : W b l = W' l b
    · by_cases h₁ : d < phaseErr (W a k - W b k)
      · rw [if_pos h₁]; omega
      by_cases h₂ : d < phaseErr (W' k b - W' l b)
      · rw [if_pos h₂]; omega
      have h := phaseErr_add (W a k - W b k) (W b k - W b l)
      rw [sub_add_sub_cancel] at h
      rw [← hk, ← hl] at h₂
      rw [if_neg (not_lt.mpr (h.trans (add_le_add (le_of_not_gt h₁) (le_of_not_gt h₂))))]
      exact Nat.zero_le _
    · rw [if_pos hl]; omega
  · rw [if_pos hk]; omega

private theorem filter_sum {α : Type} [Fintype α] (f : α → Prop) [DecidablePred f] :
    (univ.filter f).card = ∑ x, if f x then 1 else 0 := by
  simp only [sum_boole, Nat.cast_id]

private theorem coordinate_swap (f : ZMod p → ZMod p → ZMod p → ℕ) :
    (∑ b, ∑ l, ∑ k, f k l b) = ∑ k, ∑ l, ∑ b, f k l b := by
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext l
    rw [sum_comm]
  rw [sum_comm]

private theorem cluster_sum (W W' : ZMod p → ZMod p → ZMod p) (d : ℝ) :
    (∑ b, ∑ l, (clusterBad W (d+d) (W b l)).card) ≤
      p * (∑ z : ZMod p × ZMod p, (phaseBad W d z.1 z.2).card) +
      p * (∑ z : ZMod p × ZMod p, (phaseBad W' d z.1 z.2).card) +
      2*p^2 * (univ.filter (fun z : ZMod p × ZMod p => W z.1 z.2 ≠ W' z.2 z.1)).card := by
  simp only [clusterBad, phaseBad, filter_sum, Fintype.sum_prod_type]
  refine (sum_le_sum (fun b _ => sum_le_sum (fun l _ =>
    sum_le_sum (fun a _ => sum_le_sum (fun k _ => triangle_count W W' d a b k l))))).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
  have hw : (∑ b, ∑ a, ∑ k, if d < phaseErr (W a k - W b k) then 1 else 0 : ℕ) =
      ∑ a, ∑ b, ∑ k, if d < phaseErr (W a k - W b k) then 1 else 0 := sum_comm
  rw [hw, coordinate_swap (fun k l b => if d < phaseErr (W' k b - W' l b) then 1 else 0)]
  ring

theorem concentration (W W' : ZMod p → ZMod p → ZMod p) (L : ℕ) (d : ℝ)
    (hw : L * (∑ z : ZMod p × ZMod p, (phaseBad W d z.1 z.2).card) ≤ 402*p^3)
    (hw' : L * (∑ z : ZMod p × ZMod p, (phaseBad W' d z.1 z.2).card) ≤ 402*p^3)
    (hm : L * (univ.filter (fun z : ZMod p × ZMod p => W z.1 z.2 ≠ W' z.2 z.1)).card ≤
      40*p^2) :
    ∃ b, L * (clusterBad W (d+d) b).card ≤ 884*p^2 := by
  have ht : L * (∑ b, ∑ l, (clusterBad W (d+d) (W b l)).card) ≤ p * (p * (884*p^2)) := by
    refine (Nat.mul_le_mul_left _ (cluster_sum W W' d)).trans ?_
    linarith only [Nat.mul_le_mul_left p hw, Nat.mul_le_mul_left p hw',
      Nat.mul_le_mul_left (2*p^2) hm]
  by_contra! h
  have hh : (∑ _b : ZMod p, ∑ _l : ZMod p, 884*p^2) <
      ∑ b, ∑ l, L * (clusterBad W (d+d) (W b l)).card :=
    sum_lt_sum_of_nonempty univ_nonempty fun b _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun l _ => h (W b l)
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at hh
  exact (not_lt_of_ge ht) hh

end
end Green9
