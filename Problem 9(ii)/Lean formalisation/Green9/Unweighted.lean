import Green9.Reduction
import Green9.Refinement
import Green9.Tolerance

/-!
# Reduction to unweighted approximation on refinements

The extra assumption in this file concerns only uniform measure. At each
refinement we charge the change of the constants to the mean of the
weight on the *children*. Once the scale dominates the square root of
the supremum bound we can pay for the residual directly.
-/

namespace Green9
noncomputable section
open scoped BigOperators
open Finset

variable {N p m d : ℕ} [NeZero p] {J S c : ℝ}

/-- A common exact cover, with one constant per test and cell. -/
structure Cover (N d : ℕ) (ts : Fin m → ZMod p → ℝ) (S : ℝ) where
  n : ℕ
  cell : Fin n → ZMod p → ℝ
  const : Fin m → Fin n → ℝ
  good : ∀ i, GoodCell N p (S^d) (cell i)
  mass : ∀ x, ∑ i, cell i x = 1
  approx : ∀ j, oscillation cell (const j) (ts j) 1 ≤ fineTol S

/-- An exact first cover and the ability to refine at squared scales.
Neither an arbitrary weight nor a density enters this statement. -/
def RefineAt (N d : ℕ) (ts : Fin m → ZMod p → ℝ) (J : ℝ) : Prop :=
  Nonempty (Cover N d ts J) ∧
  ∀ S : ℝ, J ≤ S → (S^2)^d ≤ Real.log (2 * (N : ℝ)) →
  ∀ a : Cover N d ts S, ∃ (b : Cover N d ts (S^2)) (π : Fin b.n → Fin a.n),
    ∀ i x, a.cell i x = ∑ k, if π k = i then b.cell k x else 0

/-- An alternative sufficient analytic hypothesis. This is a definition,
and the existence of the covers for all dual tests is open in this project. -/
def UnweightedRegularity : Prop :=
  ∃ (K : ℝ) (d : ℕ), 128 ≤ K ∧ 1 ≤ d ∧
  ∀ (N p : ℕ) [Fact p.Prime], 2 ≤ N → 8 * N < p → p ≤ 16 * N →
  ∀ J : ℝ, K ≤ J → J^d ≤ Real.log (2 * (N : ℝ)) →
  ∀ ts : Fin (testBudget J) → ZMod p → ℝ,
    (∀ j, ts j ∈ dualTests p) → RefineAt N d ts J

variable {f : ZMod p → ℝ} {ts : Fin m → ZMod p → ℝ}

private theorem child_mean (hf : Controlled N f c) (hd : c * (d : ℝ) ≤ 1)
    (hJ : 2 ≤ J) (hs : J ≤ S) (b : Cover N d ts (S^2)) (i : Fin b.n) :
    (𝔼 x, b.cell i x * (J + f x)) ≤ (4 * S^2) * (𝔼 x, b.cell i x) := by
  have hsq : 1 ≤ S^2 := by nlinarith
  have hmean := hf.2 _ (one_le_pow₀ hsq) _ (b.good i)
  have hpos : 0 ≤ 𝔼 x, b.cell i x := expect_nonneg fun x _ => (b.good i).nonneg x
  have hbd := hmean.trans (mul_le_mul_of_nonneg_right (local_growth hsq hd) hpos)
  have heq : (𝔼 x, b.cell i x * (J + f x)) =
      J * (𝔼 x, b.cell i x) + corr f (b.cell i) := by
    unfold corr
    rw [mul_expect, ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    ring
  rw [heq]
  refine (add_le_add le_rfl hbd).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hpos

private theorem weight_cover (hf : Controlled N f c) (hd : c * (d : ℝ) ≤ 1)
    (hJ : 2 ≤ J) (hl : 1 ≤ Real.log (2 * (N : ℝ))) (href : RefineAt N d ts J)
    (k : ℕ) (hs : J ≤ S) (hk : (Real.log (2 * (N : ℝ)))^c ≤ 2^k * S)
    (a : Cover N d ts S) (j : Fin m) :
    oscillation a.cell (a.const j) (ts j) (fun x => J + f x) ≤ tol S / 16 := by
  have finish (T : ℝ) (ht : J ≤ T) (u : Cover N d ts T)
      (hstop : (Real.log (2 * (N : ℝ)))^c ≤ T^2) :
      oscillation u.cell (u.const j) (ts j) (fun x => J + f x) ≤ tol T / 16 := by
    have ht2 : 2 ≤ T := hJ.trans ht
    have htop (x) : J + f x ≤ 2 * T^2 := by nlinarith [(hf.1 x).2]
    exact (oscillation_bound _ _ _ _ _ (fun i => (u.good i).nonneg) htop).trans
      ((mul_le_mul_of_nonneg_left (u.approx j) (by positivity)).trans (fineTol_end ht2))
  induction k generalizing S with
  | zero =>
    rw [pow_zero, one_mul] at hk
    exact finish S hs a (by nlinarith)
  | succ k ih =>
    have hs2 : 2 ≤ S := hJ.trans hs
    have hsq : 2*S ≤ S^2 := by nlinarith
    by_cases hstop : (Real.log (2 * (N : ℝ)))^c ≤ S^2
    · exact finish S hs a hstop
    have hnext := budget_bound hl hd (sq_nonneg S) (le_of_not_ge hstop)
    obtain ⟨b, π, hπ⟩ := href.2 S hs hnext a
    have hb : (Real.log (2 * (N : ℝ)))^c ≤ 2^k * S^2 := by
      rw [pow_succ, mul_assoc] at hk
      exact hk.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have ihb := ih (by linarith : J ≤ S^2) hb b
    have step := oscillation_step a.cell (a.const j) b.cell (b.const j) (ts j)
      (fun x => J + f x) π (4 * S^2) (fun i => (b.good i).nonneg)
      (fun x => add_nonneg (by linarith) (hf.1 x).1) (by positivity)
      (child_mean hf hd hJ hs b) hπ
    exact step.trans ((add_le_add ihb
      (mul_le_mul_of_nonneg_left (add_le_add (a.approx j) (b.approx j))
        (by positivity))).trans (fineTol_step hs2))

/-- Weighted approximation follows by a finite sequence of refinements. -/
theorem dualRegularity_of_unweighted (h : UnweightedRegularity) : DualRegularity := by
  obtain ⟨K,d,hK,hd,H⟩ := h
  refine ⟨K,d,hK,hd,?_⟩
  intro N p hp hn hlo hhi J hJ hL c f _hc hcd hf ts hts
  have hj : 2 ≤ J := by linarith
  have hj1 : 1 ≤ J := by linarith
  have hl := (one_le_pow₀ hj1).trans hL
  have href := H N p hn hlo hhi J hJ hL ts hts
  obtain ⟨a⟩ := href.1
  refine ⟨a.n, a.cell, a.const, a.good, ?_, ?_⟩
  · simp only [a.mass, sub_self, abs_zero, mul_zero, expect_const_zero]
    exact div_nonneg (tol_pos (by linarith : 0 < J)).le (by norm_num)
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((Real.log (2 * (N : ℝ)))^c)
      (by norm_num : (1:ℝ) < 2)
    exact weight_cover hf hcd hj hl href k le_rfl
      (hk.le.trans (le_mul_of_one_le_right (by positivity) hj1)) a

theorem r5_bound_of_unweighted (h : UnweightedRegularity) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c :=
  r5_bound_of_dualRegularity (dualRegularity_of_unweighted h)

end
end Green9
