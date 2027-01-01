import Green9.Unweighted

/-!
# Assembling local refinements

Each parent supplies its own finite family of children and constants.
Indexing children by pairs records the parent map and lets the local
oscillation budgets sum to the required global bound.
-/

namespace Green9
open scoped BigOperators
open Finset

/-- Assemble a common cover from subdivisions of the individual parents. -/
theorem assemble {N p m n d : ℕ} [NeZero p] {S : ℝ} {ts : Fin m → ZMod p → ℝ}
    (a : Fin n → ZMod p → ℝ) (hm : ∀ x, ∑ i, a i x = 1)
    (hs : ∀ i, ∃ (l : ℕ) (v : Fin l → ZMod p → ℝ) (b : Fin m → Fin l → ℝ),
      (∀ k, GoodCell N p (S^d) (v k)) ∧ (∀ x, ∑ k, v k x = a i x) ∧
        ∀ j, oscillation v (b j) (ts j) 1 ≤ fineTol S * (𝔼 x, a i x)) :
    ∃ (b : Cover N d ts S) (π : Fin b.n → Fin n),
      ∀ i x, a i x = ∑ k, if π k = i then b.cell k x else 0 := by
  classical
  choose l v b H using hs
  let I := Σ i : Fin n, Fin (l i)
  let e := (Fintype.equivFin I).symm
  have split_sum (F : I → ℝ) :
      (∑ k, F (e k)) = ∑ i : Fin n, ∑ k : Fin (l i), F ⟨i, k⟩ :=
    (e.sum_comp F).trans (Fintype.sum_sigma F)
  let cell (k : Fin (Fintype.card I)) := v (e k).1 (e k).2
  let const (j : Fin m) (k : Fin (Fintype.card I)) := b (e k).1 j (e k).2
  have good (k) : GoodCell N p (S^d) (cell k) := (H (e k).1).1 (e k).2
  have mass (x) : ∑ k, cell k x = 1 := by
    calc
      _ = ∑ i, ∑ k, v i k x := split_sum (fun z => v z.1 z.2 x)
      _ = ∑ i, a i x := sum_congr rfl fun i _ => (H i).2.1 x
      _ = 1 := hm x
  have approx (j) : oscillation cell (const j) (ts j) 1 ≤ fineTol S := by
    calc
      _ = ∑ i, oscillation (v i) (b i j) (ts j) 1 :=
        split_sum (fun z => 𝔼 x, v z.1 z.2 x * (1 : ℝ) * |ts j x - b z.1 j z.2|)
      _ ≤ ∑ i, fineTol S * (𝔼 x, a i x) := sum_le_sum fun i _ => (H i).2.2 j
      _ = fineTol S := by
        rw [← mul_sum, ← expect_sum_comm]
        simp only [hm, Fintype.expect_const, mul_one]
  refine ⟨⟨Fintype.card I, cell, const, good, mass, approx⟩, fun k => (e k).1, ?_⟩
  intro i x
  symm
  calc
    _ = ∑ j : Fin n, ∑ k : Fin (l j), if j = i then v j k x else 0 :=
      split_sum (fun z => if z.1 = i then v z.1 z.2 x else 0)
    _ = a i x := by
      simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
      exact (H i).2.1 x

end Green9
