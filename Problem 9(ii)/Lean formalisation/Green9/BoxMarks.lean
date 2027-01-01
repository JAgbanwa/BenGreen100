import Green9.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Average cost of marked base points

For each index take the proportion of offsets marking the base point.
Averaging over base points first gives the sum of the density bounds.
-/

namespace Green9
open Finset
open scoped BigOperators

variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

noncomputable def markCost (E : ι → ℕ → ℕ → Finset (ZMod p × ZMod p))
    (D : ℕ) (z : ZMod p × ZMod p) : ℝ :=
  ∑ i, 𝔼 w : Fin D × Fin D, if z ∈ E i w.1.val w.2.val then (1:ℝ) else 0

omit [NeZero p] in
theorem mark_nonneg (E : ι → ℕ → ℕ → Finset (ZMod p × ZMod p))
    (D : ℕ) (z : ZMod p × ZMod p) : 0 ≤ markCost E D z := by
  refine sum_nonneg fun i _ => expect_nonneg fun w _ => ?_
  split <;> norm_num

theorem mark_bound (E : ι → ℕ → ℕ → Finset (ZMod p × ZMod p)) (D L : ℕ)
    (hL : 0 < L) (hD : 0 < D)
    (hE : ∀ i t u, t ≤ D → u ≤ D → L * (E i t u).card ≤ 894*p^2) :
    (𝔼 z, markCost E D z) ≤ (Fintype.card ι : ℝ) * (894 / (L:ℝ)) := by
  haveI : NeZero D := ⟨hD.ne'⟩
  unfold markCost
  rw [expect_sum_comm]
  refine le_trans (b := ∑ _i : ι, 894 / (L:ℝ)) (sum_le_sum ?_) (by simp)
  intro i _
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro w _
  let T := E i w.1.val w.2.val
  have hc : L * T.card ≤ 894 * p^2 := hE i _ _ w.1.isLt.le w.2.isLt.le
  have he : (𝔼 z, if z ∈ T then (1 : ℝ) else 0) = (T.card : ℝ) / (p : ℝ)^2 := by
    simp [Fintype.expect_eq_sum_div_card, ZMod.card, sq]
  refine le_trans he.le ?_
  have hp : 0 < p := NeZero.pos p
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (T.card : ℝ)]
  exact_mod_cast hc

end Green9
