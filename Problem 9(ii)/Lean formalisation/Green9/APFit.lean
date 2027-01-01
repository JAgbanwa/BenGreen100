import Green9.StepPartition

/-!
# Simultaneous approximation by a disjoint progression partition

This formulation works entirely with natural numbers. The target length
is a lower bound for every child. Each test has its own constants, while
the children and the partition identity are common to the whole list.
-/
namespace Green9
open Finset
variable {ι : Type}

/-- Mean absolute error on a shared exact partition. -/
def APFit (P : Finset ℕ) (T : ι → ℕ → ℝ) (L : ℕ) (ε : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (u d l : κ → ℕ) (b : ι → κ → ℝ),
    (∀ j, 0 < d j ∧ L ≤ l j ∧ progression (u j) (d j) (l j) ⊆ P) ∧
    (∀ x ∈ P, ∃! j, x ∈ progression (u j) (d j) (l j)) ∧
    ∀ i, ∑ j, ∑ x ∈ progression (u j) (d j) (l j), |T i x - b i j| ≤ ε * P.card

theorem range_progression (l : ℕ) : progression 0 1 l = range l := by
  ext x
  simp only [progression,mem_image,mem_Icc,mem_range,Nat.mul_one,Nat.zero_add]
  constructor
  · rintro ⟨j,hj,h⟩
    omega
  · intro hx
    exact ⟨x+1,by omega,by omega⟩

end Green9
