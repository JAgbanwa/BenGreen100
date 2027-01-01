import Green9.Local

/-!
# Combining approximations on a common family of cells

For each test, sum the constants supplied for its individual terms.
The error from the uniform remainder is charged once against the
total cell mass. The other errors add over the terms.
-/

namespace Green9
open Finset
open scoped BigOperators

theorem split_of_sum {N p m : ℕ} [NeZero p] {ι : Type} [Fintype ι] {D S : ℝ}
    (t : Fin m → ZMod p → ℝ) (u : ZMod p → ℝ)
    (T : Fin m → ι → ZMod p → ℝ) (hS : 0 < S) (hM : 0 < Fintype.card ι)
    (hu : ∀ x, 0 ≤ u x) (ht : ∀ j x, |t j x - ∑ i, T j i x| ≤ fineTol S / 2)
    (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : Fin m → ι → Fin n → ℝ)
    (hv : ∀ k, GoodCell N p D (v k)) (hm : ∀ x, ∑ k, v k x = u x)
    (hb : ∀ j i, oscillation v (b j i) (T j i) 1 ≤
      fineTol S / (2 * Fintype.card ι) * (𝔼 x, u x)) :
    Split N D S t u := by
  refine ⟨n, v, fun j k => ∑ i, b j i k, hv, hm, ?_⟩
  intro j
  have hpt (k : Fin n) (x : ZMod p) :
      v k x * (1 : ZMod p → ℝ) x * |t j x - ∑ i, b j i k| ≤
      v k x * (fineTol S / 2) + ∑ i, v k x * (1 : ZMod p → ℝ) x *
        |T j i x - b j i k| := by
    simp only [Pi.one_apply, mul_one, ← mul_sum, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ ((hv k).nonneg x)
    refine (abs_sub_le (t j x) (∑ i, T j i x) (∑ i, b j i k)).trans ?_
    apply add_le_add (ht j x)
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hsum : ∑ i, oscillation v (b j i) (T j i) 1 ≤ fineTol S / 2 * (𝔼 x, u x) := by
    refine (sum_le_sum (s := univ) (fun i _ => hb j i)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hMp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hM
    field_simp
    ring
  calc
    _ ≤ ∑ k, 𝔼 x, (v k x * (fineTol S / 2) +
        ∑ i, v k x * (1 : ZMod p → ℝ) x * |T j i x - b j i k|) :=
      sum_le_sum fun k _ => expect_le_expect fun x _ => hpt k x
    _ = (𝔼 x, u x * (fineTol S / 2)) + ∑ i, oscillation v (b j i) (T j i) 1 := by
      simp only [expect_add_distrib, expect_sum_comm, sum_add_distrib]
      congr 1
      · rw [← expect_sum_comm]
        simp only [← sum_mul, hm]
      · rw [sum_comm]
        rfl
    _ ≤ (𝔼 x, u x * (fineTol S / 2)) + fineTol S / 2 * (𝔼 x, u x) :=
      add_le_add le_rfl hsum
    _ ≤ _ := by
      rw [← expect_mul]
      have hnonneg : 0 ≤ fineTol S * (𝔼 x, u x) :=
        mul_nonneg (fineTol_pos hS).le (expect_nonneg fun x _ => hu x)
      linarith only [hnonneg]

/-- The uniform errors in a two-stage expansion add over the outer terms. -/
theorem nested_error {α : Type} {m n : ℕ} (hm : 0 < m) (t : α → ℝ)
    (T : Fin m → α → ℝ) (G : Fin m → Fin n → α → ℝ) (ε : ℝ)
    (h1 : ∀ x, |t x - ∑ i, T i x| ≤ ε / 4)
    (h2 : ∀ i x, |T i x - ∑ j, G i j x| ≤ ε / (4 * m)) :
    ∀ x, |t x - ∑ z : Fin m × Fin n, G z.1 z.2 x| ≤ ε / 2 := by
  intro x
  rw [Fintype.sum_prod_type]
  refine (abs_sub_le (t x) (∑ i, T i x) (∑ i, ∑ j, G i j x)).trans ?_
  rw [← sum_sub_distrib]
  calc
    _ ≤ ε / 4 + ∑ _i : Fin m, ε / (4 * m) :=
      add_le_add (h1 x) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h2 i x))
    _ = ε / 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
      field_simp
      ring

end Green9
