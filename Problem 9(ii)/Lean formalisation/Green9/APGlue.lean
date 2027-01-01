import Green9.APFit

/-!
# Combining simultaneous approximations on a disjoint cover

A dependent pair records a block and one of its children. The exact
partition identity lets the errors on different blocks be added with
their original weights. A global perturbation is charged once.
-/
namespace Green9
open Finset

theorem APFit.glue {ι κ : Type} [Fintype κ] {P : Finset ℕ}
    {T : ι → ℕ → ℝ} {L : ℕ} {ε : ℝ} (A : κ → Finset ℕ)
    (hsub : ∀ i, A i ⊆ P) (hcover : ∀ x ∈ P, ∃! i, x ∈ A i)
    (h : ∀ i, APFit (A i) T L ε) : APFit P T L ε := by
  unfold APFit at h
  choose τ inst u d l b ht hc he using h
  letI : ∀ i, Fintype (τ i) := inst
  refine ⟨Σ i, τ i, inferInstance,fun z => u z.1 z.2,fun z => d z.1 z.2,
    fun z => l z.1 z.2,fun a z => b z.1 a z.2,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    exact ⟨(ht i j).1,(ht i j).2.1,(ht i j).2.2.trans (hsub i)⟩
  · intro x hx
    obtain ⟨i,hi,hui⟩ := hcover x hx
    obtain ⟨j,hj,huj⟩ := hc i x hi
    refine ⟨⟨i,j⟩,hj,?_⟩
    rintro ⟨v,w⟩ hvw
    have hv : v = i := hui v ((ht v w).2.2 hvw)
    subst v
    exact congrArg (Sigma.mk i) (huj w hvw)
  · intro a
    have hcard : ∑ i, ((A i).card : ℝ) = P.card := by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        sum_over_partition A hsub hcover (fun _ => 1)
    rw [Fintype.sum_sigma]
    apply (sum_le_sum (s := univ) (fun i _ => he i a)).trans
    rw [← mul_sum,hcard]

theorem APFit.perturb {ι : Type} {P : Finset ℕ} {T U : ι → ℕ → ℝ}
    {L : ℕ} {ε δ : ℝ} (h : APFit P U L ε)
    (herr : ∀ i, ∑ x ∈ P, |T i x - U i x| ≤ δ * P.card) :
    APFit P T L (δ+ε) := by
  obtain ⟨κ,inst,u,d,l,b,ht,hc,he⟩ := h
  let A (j : κ) := progression (u j) (d j) (l j)
  refine ⟨κ,inst,u,d,l,b,ht,hc,?_⟩
  intro i
  calc
    _ ≤ ∑ j, ∑ x ∈ A j, (|T i x - U i x| + |U i x - b i j|) :=
      sum_le_sum fun j _ => sum_le_sum fun x _ => abs_sub_le _ _ _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_over_partition A (fun j => (ht j).2.2) hc (fun x => |T i x - U i x|),add_mul]
      exact add_le_add (herr i) (he i)

end Green9
