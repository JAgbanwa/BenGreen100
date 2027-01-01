import Green9.Extraction

/-!
# Simultaneously selecting subsets of graph rows

A chosen subset of each row defines a single smaller domain for the
matrix. Because the last coordinate is determined by the first two,
summing the sizes of the selected graphs counts each retained entry once.
-/

namespace Green9
open Finset
open scoped Pointwise

/-- At first coordinate h, record the second coordinate and its value. -/
def row {p : ℕ} [NeZero p] (r : ZMod p → ZMod p → ZMod p)
    (D : Finset (ZMod p × ZMod p)) (h : ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.filter (fun z => (h,z.1) ∈ D ∧ r h z.1 = z.2)

theorem row_mono {p : ℕ} [NeZero p] (r : ZMod p → ZMod p → ZMod p)
    {D E : Finset (ZMod p × ZMod p)} (h : D ⊆ E) (i : ZMod p) :
    row r D i ⊆ row r E i := by
  intro z hz
  obtain ⟨hu, hd, he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hu, h hd, he⟩

/-- The row graphs account for every entry of the domain exactly once. -/
theorem sum_row_card {p : ℕ} [NeZero p] (r : ZMod p → ZMod p → ZMod p)
    (D : Finset (ZMod p × ZMod p)) :
    ∑ i, ((row r D i).card : ℝ) = D.card := by
  have he (i : ZMod p) : (row r D i).card = (D.filter fun z => z.1 = i).card := by
    refine card_bij (fun z _ => (i,z.1)) ?_ ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).2.1, rfl⟩
    · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv h
      have hx : x = u := (Prod.mk.inj h).2
      have hy : r i x = y := (mem_filter.mp hxy).2.2
      have hv : r i u = v := (mem_filter.mp huv).2.2
      subst u
      rw [← hy, ← hv]
    · rintro ⟨x, y⟩ hz
      obtain ⟨hd, hx⟩ := mem_filter.mp hz
      change x = i at hx
      subst x
      exact ⟨(y,r i y), mem_filter.mpr ⟨mem_univ _, hd, rfl⟩, rfl⟩
  simp_rw [he]
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter D univ Prod.fst]
  simp

/-- Rowwise extraction, allowing a fixed loss in the lower bound in each
row. The loss is absorbed by the density assumption on the entire domain. -/
theorem select_rows {p : ℕ} [NeZero p] (r : ZMod p → ZMod p → ZMod p)
    (D : Finset (ZMod p × ZMod p)) {η δ B : ℝ} (_hη : 0 < η) (_hδ : 0 < δ)
    (_hB : 0 ≤ B) (hd : δ * (p : ℝ)^2 ≤ D.card)
    (h : ∀ i, ∃ X : Finset (ZMod p × ZMod p), X ⊆ row r D i ∧
      η^2 / 8 * (((row r D i).card : ℝ) - δ * p / 2) ≤ X.card ∧
      ((X+X).card : ℝ) ≤ B * p) :
    ∃ U : Finset (ZMod p × ZMod p), U ⊆ D ∧
      (η^2 * δ / 16) * (p : ℝ)^2 ≤ U.card ∧
      ∀ i, ((row r U i + row r U i).card : ℝ) ≤ B * p := by
  choose X hx hsize hsum using h
  let U := D.filter (fun z => (z.2, r z.1 z.2) ∈ X z.1)
  have he (i : ZMod p) : row r U i = X i := by
    ext z
    constructor
    · intro hz
      obtain ⟨_, hu, hz'⟩ := mem_filter.mp hz
      have hm : (z.1, r i z.1) ∈ X i := (mem_filter.mp hu).2
      rw [hz'] at hm
      exact hm
    · intro hz
      obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp (hx i hz)
      refine mem_filter.mpr ⟨h₁, mem_filter.mpr ⟨h₂, ?_⟩, h₃⟩
      change (z.1, r i z.1) ∈ X i
      rw [h₃]
      exact hz
  refine ⟨U, filter_subset _ _, ?_, ?_⟩
  · have hh := sum_le_sum (s := univ) (fun i _ => hsize i)
    simp_rw [← he] at hh
    rw [← mul_sum, sum_sub_distrib, sum_row_card, sum_const, nsmul_eq_mul,
      card_univ, ZMod.card, sum_row_card] at hh
    have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg η)
    linarith only [hm, hh]
  · intro i
    rw [he]
    exact hsum i

end Green9
