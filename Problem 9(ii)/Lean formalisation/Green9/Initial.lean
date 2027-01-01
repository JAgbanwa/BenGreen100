import Green9.Unweighted

/-!
# The initial cover and the exterior cells

The interval is one ordinary progression, and its complement in the cyclic
group is an allowed exterior cell. Exterior cells admit exact refinement
for every finite family of tests by separating individual points.
-/

namespace Green9
noncomputable section
open Finset
open scoped BigOperators

private theorem unit_progression (N : ℕ) :
    progression 1 1 N = Icc 1 N := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp ht
    rw [mul_one]
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro hx
    have hl := (mem_Icc.mp hx).1
    exact mem_image.mpr ⟨x, hx, by rw [mul_one]; omega⟩

/-- Two cells suffice at logarithmic length ratio one. -/
theorem initial_cells {N p : ℕ} [NeZero p] (hN : 2 ≤ N) :
    ∃ (n : ℕ) (u : Fin n → ZMod p → ℝ),
      (∀ i, GoodCell N p 1 (u i)) ∧ ∀ x, ∑ i, u i x = 1 := by
  let I := indicator p (Icc 1 N)
  let u (i : Fin 2) (x : ZMod p) := if i = 0 then I x else 1 - I x
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  refine ⟨2, u, ?_, ?_⟩
  · intro i
    fin_cases i
    · left
      refine ⟨1, 1, N, by decide, by omega, ?_, ?_, 1, zero_le_one, ?_⟩
      · rw [unit_progression]
      · rw [div_self hlog.ne']
      · funext x
        simp [u, I, unit_progression]
    · right
      intro x
      by_cases hx : x.val ∈ Icc 1 N <;> simp [u, I, indicator, hx, -mem_Icc]
  · intro x
    simp [Fin.sum_univ_two, u]

/-- Every exterior cell can be split pointwise. The resulting constants
interpolate all the tests simultaneously, so each oscillation is zero. -/
theorem exterior_split {N p m : ℕ} [NeZero p] {u : ZMod p → ℝ}
    (hu : ∀ x, 0 ≤ u x ∧ (x.val ∈ Finset.Icc 1 N → u x = 0))
    (ts : Fin m → ZMod p → ℝ) (D : ℝ) :
    ∃ (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : Fin m → Fin n → ℝ),
      (∀ i, GoodCell N p D (v i)) ∧ (∀ x, ∑ i, v i x = u x) ∧
        ∀ j, oscillation v (b j) (ts j) 1 = 0 := by
  let e := Fintype.equivFin (ZMod p)
  let v (i : Fin (Fintype.card (ZMod p))) (x : ZMod p) := if i = e x then u x else 0
  let b (j : Fin m) (i : Fin (Fintype.card (ZMod p))) := ts j (e.symm i)
  refine ⟨_, v, b, ?_, ?_, ?_⟩
  · intro i
    right
    intro x
    by_cases h : i = e x
    · simpa only [v, if_pos h] using hu x
    · simp [v, h]
  · intro x
    simp [v]
  · intro j
    apply sum_eq_zero
    intro i _
    apply expect_eq_zero
    intro x _
    by_cases h : i = e x
    · simp [v, b, h]
    · simp [v, h]

end
end Green9
