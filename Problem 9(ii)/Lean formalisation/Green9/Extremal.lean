import Green9.Gap
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The extremal function and the normalized indicators

The maximum is attained even for the empty interval. Its logarithmic
upper bound is equivalent to the uniform assertion about all AP-free
sets. On a record interval the two functions in the count gap have
exactly the same mean over the cyclic group.
-/

namespace Green9
open scoped BigOperators
noncomputable section

private def eligible (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 N).powerset.filter APFree

private theorem mem_eligible {N : ℕ} {A : Finset ℕ} :
    A ∈ eligible N ↔ A ⊆ Finset.Icc 1 N ∧ APFree A := by
  classical
  simp only [eligible, Finset.mem_filter, Finset.mem_powerset]

/-- Largest size of a subset of [1,N] containing no nonconstant five-term AP. -/
def r5 (N : ℕ) : ℕ := (eligible N).sup Finset.card

theorem r5_attained (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ APFree A ∧ r5 N = A.card := by
  have he : APFree ∅ := by
    intro a d ha
    have h := ha 0 (by decide)
    simp at h
  have hne : (eligible N).Nonempty :=
    ⟨∅, mem_eligible.mpr ⟨Finset.empty_subset _, he⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup (eligible N) hne Finset.card
  exact ⟨A, (mem_eligible.mp hA).1, (mem_eligible.mp hA).2, hmax⟩

theorem card_le_r5 {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hf : APFree A) : A.card ≤ r5 N :=
  Finset.le_sup (f := Finset.card) (mem_eligible.mpr ⟨hA, hf⟩)

/-- The formulation with the extremal function and the formulation
quantifying over all progression-free subsets have identical content. -/
theorem problem9ii_iff_r5 : Problem9ii ↔
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c := by
  constructor
  · rintro ⟨c, C, hc, hC, hbound⟩
    refine ⟨c, C, hc, hC, ?_⟩
    intro N hN
    obtain ⟨A, hA, hf, heq⟩ := r5_attained N
    rw [heq]
    exact hbound N hN A hA hf
  · rintro ⟨c, C, hc, hC, hbound⟩
    refine ⟨c, C, hc, hC, ?_⟩
    intro N hN A hA hf
    exact (Nat.cast_le.mpr (card_le_r5 hA hf)).trans (hbound N hN)

theorem interval_bounds (p N : ℕ) [NeZero p] (x : ZMod p) :
    0 ≤ indicator p (Finset.Icc 1 N) x ∧ indicator p (Finset.Icc 1 N) x ≤ 1 := by
  unfold indicator
  split <;> norm_num

/-- All members of the interval have distinct representatives modulo p. -/
theorem sum_indicator {p N : ℕ} [NeZero p] {A : Finset ℕ} (hp : N < p)
    (hA : A ⊆ Finset.Icc 1 N) : (∑ x : ZMod p, indicator p A x) = (A.card : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply congrArg Nat.cast
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  · exact fun _ _ _ _ heq => ZMod.val_injective p heq
  · intro a ha
    have hlt : a < p := ((Finset.mem_Icc.mp (hA ha)).2).trans_lt hp
    have hv : (a : ZMod p).val = a := ZMod.val_natCast_of_lt hlt
    exact ⟨(a : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm ▸ ha⟩, hv⟩

/-- The two means on the ambient group both equal N/p. -/
theorem equal_mean {p N : ℕ} [NeZero p] {c : ℝ} {A : Finset ℕ}
    (hN : 2 ≤ N) (hp : 8 * N < p) (hr : IsRecord c N A) :
    (𝔼 x, rescaled N p A x) = 𝔼 x, indicator p (Finset.Icc 1 N) x := by
  have hlt : N < p := by omega
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  unfold rescaled
  rw [← Finset.mul_sum, sum_indicator hlt hr.1, sum_indicator hlt (Finset.Subset.refl _),
    Nat.card_Icc, Nat.add_sub_cancel]
  congr 1
  calc
    _ = ((A.card : ℝ) / N)⁻¹ * (((A.card : ℝ) / N) * N) := by
      rw [div_mul_cancel₀ _ hpos.ne']
    _ = (N : ℝ) := inv_mul_cancel_left₀ (hr.density_pos (by omega)).ne' _

end
end Green9
