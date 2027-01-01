import Green9.Dual
import Green9.Model

/-!
# An explicit finite transfer at successive scales

The test class is the same at every scale. To pass between two bounded
models it suffices to test their residuals against a single normalized dual.
This avoids assuming a triangle inequality for a new abstract seminorm.
-/
namespace Green9
noncomputable section
open scoped BigOperators
open Finset

/-- Tolerance for a model at height J. It is a constant times J^(-143). -/
def tol (J : ℝ) : ℝ := ((1 / J^8)^16) / (4 * (4*J)^15)

theorem tol_pos {J : ℝ} (h : 0 < J) : 0 < tol J := by
  unfold tol
  positivity

theorem tol_double {J : ℝ} (h : 0 < J) : tol (2*J) ≤ tol J := by
  have hj : J ≤ 2*J := by linarith
  unfold tol
  gcongr

variable {p : ℕ} [Fact p.Prime]

def GoodModel (f g : ZMod p → ℝ) (J : ℝ) : Prop :=
  (∀ x, |g x| ≤ J) ∧ ∀ t ∈ dualTests p, |corr (f - g) t| ≤ 2 * tol J

theorem model_step (hp : 8 < p) {J : ℝ} (hJ : 0 < J) {f g h : ZMod p → ℝ}
    (hg : GoodModel f g J) (hh : GoodModel f h (2*J)) :
    |normalizedCount p h - normalizedCount p g| ≤ 80 / J^4 := by
  have bound (x) : |(h - g) x| ≤ 4*J := by
    rw [Pi.sub_apply]
    linarith [abs_sub (h x) (g x), hh.1 x, hg.1 x]
  have discrepancy (t) (ht : t ∈ dualTests p) :
      |corr (h - g) t| ≤ 4 * tol J := by
    have e : corr (h - g) t = corr (f - g) t - corr (f - h) t := by
      unfold corr
      rw [← expect_sub_distrib]
      apply expect_congr rfl
      intro x _
      simp only [Pi.sub_apply]
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [hg.2 t ht, hh.2 t ht, tol_double hJ]
  have hcube := dual_detect _ (by positivity : 0 < 4*J) bound discrepancy
  have he : (4*J)^15 * (4 * tol J) = (1/J^8)^16 := by
    unfold tol
    rw [← mul_assoc, mul_comm ((4*J)^15), mul_div_cancel₀ _ (by positivity)]
  rw [he] at hcube
  have hcount := transfer hp h g (2*J) (1/J^8) (by positivity) (by positivity)
    hh.1 (fun x => (hg.1 x).trans (by linarith)) hcube
  refine hcount.trans (le_of_eq ?_)
  field_simp
  ring

/-- The gap to the true count from the initial model is at most 160/K^4,
independently of the number of scales needed to reach the original function. -/
theorem multiscale (hp : 8 < p) {f : ZMod p → ℝ} {K : ℝ} (hK : 0 < K)
    (models : ∀ J : ℝ, K ≤ J → (∃ x, J < |f x|) → ∃ g, GoodModel f g J)
    (n : ℕ) {J : ℝ} (hJ : K ≤ J) (hf : ∀ x, |f x| ≤ 2^n * J)
    {g : ZMod p → ℝ} (hg : GoodModel f g J) :
    |normalizedCount p f - normalizedCount p g| ≤ 160 / J^4 := by
  have hj := hK.trans_le hJ
  induction n generalizing J g with
  | zero =>
    have hself : GoodModel f f (2*J) := by
      constructor
      · intro x
        simpa using (hf x).trans (show (2:ℝ)^0 * J ≤ 2*J by norm_num; linarith)
      · intro t _
        simp [corr, (tol_pos (show 0 < 2*J by positivity)).le]
    exact (model_step hp hj hg hself).trans (by gcongr; norm_num)
  | succ n ih =>
    have hJ' : K ≤ 2*J := by linarith
    have hf' (x) : |f x| ≤ 2^n * (2*J) := by simpa [pow_succ, mul_assoc] using hf x
    have hs : ∃ h, GoodModel f h (2*J) := by
      by_cases hl : ∃ x, 2*J < |f x|
      · exact models (2*J) hJ' hl
      push_neg at hl
      exact ⟨f, hl, fun t _ => by simp [corr, (tol_pos (show 0 < 2*J by positivity)).le]⟩
    obtain ⟨h,hh⟩ := hs
    have hrec := ih hJ' hf' hh (by positivity)
    refine (abs_sub_le _ (normalizedCount p h) _).trans
      ((add_le_add hrec (model_step hp hj hg hh)).trans ?_)
    rw [show (160 : ℝ) / (2*J)^4 = 10 / J^4 by field_simp; ring, ← add_div]
    gcongr; norm_num
end
end Green9
