import Green9.APFit

/-!
# Averages and sums on the same progression partition

Combining the constants on each cell leaves the cover unchanged. Averaging
preserves the error bound, and summing costs the number of summands.
-/

namespace Green9
open Finset
open scoped BigOperators

variable {ι α : Type} {P : Finset ℕ} {L : ℕ} {ε δ : ℝ}

theorem APFit.mono {T : ι → ℕ → ℝ} (h : APFit P T L ε) (hle : ε ≤ δ) :
    APFit P T L δ := by
  obtain ⟨κ,hκ,u,d,l,b,hs,hcover,herr⟩ := h
  exact ⟨κ,hκ,u,d,l,b,hs,hcover,fun i =>
    (herr i).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

variable [Fintype α] {T : ι × α → ℕ → ℝ}

theorem APFit.average [Nonempty α] (h : APFit P T L ε) :
    APFit P (fun i x => 𝔼 a, T (i,a) x) L ε := by
  obtain ⟨κ,hκ,u,d,l,b,hs,hcover,herr⟩ := h
  refine ⟨κ,hκ,u,d,l,fun i j => 𝔼 a, b (i,a) j,hs,hcover,?_⟩
  intro i
  simp only [← expect_sub_distrib]
  refine (sum_le_sum fun j _ => sum_le_sum fun x _ => abs_expect_le _ _).trans ?_
  simp only [← expect_sum_comm]
  exact expect_le univ_nonempty (fun a _ => herr (i,a))

theorem APFit.sum (h : APFit P T L ε) :
    APFit P (fun i x => ∑ a, T (i,a) x) L (Fintype.card α * ε) := by
  obtain ⟨κ,hκ,u,d,l,b,hs,hcover,herr⟩ := h
  refine ⟨κ,hκ,u,d,l,fun i j => ∑ a, b (i,a) j,hs,hcover,?_⟩
  intro i
  simp only [← sum_sub_distrib]
  refine (sum_le_sum fun j _ => sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_
  have hcomm (j : κ) :
      ∑ x ∈ progression (u j) (d j) (l j), ∑ a, |T (i,a) x - b (i,a) j| =
      ∑ a, ∑ x ∈ progression (u j) (d j) (l j), |T (i,a) x - b (i,a) j| := sum_comm
  simp only [hcomm]
  rw [sum_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using
    sum_le_sum (s := univ) (fun a _ => herr (i,a))

end Green9
