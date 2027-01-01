import Green9.APMap
import Green9.APGlue

/-!
# Lifting a common block estimate to the parent
-/
namespace Green9
open Finset
variable {ι : Type} {L l q m : ℕ} {ε δ : ℝ} {T U : ι → ℕ → ℝ} {P : Finset ℕ}

theorem APFit.pointwise (h : APFit P U L ε) (herr : ∀ i, ∀ x ∈ P, |T i x - U i x| ≤ δ) :
    APFit P T L (δ+ε) := by
  refine h.perturb ?_
  intro i
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (herr i)

theorem fit_shift_blocks (hq : 0 < q) (hm : 0 < m) (hs : q*m ≤ l)
    (h : ∀ a k : ℕ, m ≤ k → k ≤ 2*m →
      APFit (range k) (fun i t => T i (a+q*t)) L ε) :
    APFit (range l) T L ε := by
  obtain ⟨n,u,d,hc,hcover,_⟩ :=
    step_partition (a := 0) (q := 1) (by decide) hq hm hs
  rw [range_progression] at hc hcover
  refine APFit.glue (fun j => progression (u j) (1*q) (d j))
    (fun j => (hc j).2.2) hcover ?_
  intro j
  rw [one_mul]
  exact APFit.map hq (h _ _ (hc j).1 (hc j).2.1)

end Green9
