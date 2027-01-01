import Green9.SimultaneousStep

namespace Green9
open Finset

private theorem phase_bin {p H : ℕ} [NeZero p] (x y : ZMod p) (hH : 16 ≤ H)
    (h : x.val * H / p = y.val * H / p) : phaseErr (x - y) ≤ 32 / (H : ℝ) := by
  have hp := NeZero.pos p
  have hx := Nat.lt_mul_div_succ (x.val * H) hp
  have hy := Nat.lt_mul_div_succ (y.val * H) hp
  rw [Nat.mul_add, Nat.mul_one, h] at hx
  rw [Nat.mul_add, Nat.mul_one, ← h] at hy
  have h₁ := Nat.mul_div_le (x.val * H) p
  have h₂ := Nat.mul_div_le (y.val * H) p
  have hdiff : |((x.val * H : ℕ) : ℤ) - ((y.val * H : ℕ) : ℤ)| ≤ (p : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (H : ℤ))] at hdiff
  have hv := phase_variation (p := p) (L := 1) (H := H) (x := x.val) (y := y.val) (r := 1)
    (by omega) (by omega) ⟨0, by
      simp only [Nat.cast_one, mul_one, zero_mul, sub_zero]
      omega⟩
  rw [phaseErr_sub_eq]
  simpa using hv

/-- Two of the first K+1 phase vectors lie in the same box, even when the
coordinates are arbitrary functions of the index. -/
theorem phase_collision {p H K : ℕ} [NeZero p] (S : Finset (ZMod p))
    (f : ℕ → ZMod p → ZMod p) (hH : 16 ≤ H) (hK : H^S.card ≤ K) :
    ∃ i j : ℕ, i < j ∧ j ≤ K ∧ ∀ a ∈ S, phaseErr (f j a - f i a) ≤ 32 / (H : ℝ) := by
  let box (k : Fin (K+1)) (a : S) : Fin H :=
    ⟨(f k.val a.val).val * H / p, (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (by
      rw [Nat.mul_comm H p]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (by omega))⟩
  have hc : Fintype.card (↥S → Fin H) < Fintype.card (Fin (K+1)) := by
    simpa [Fintype.card_fun] using Nat.lt_succ_of_le hK
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt box hc
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (K+1), i.val < j.val ∧ box j = box i := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, hxy.symm⟩
    · exact ⟨y, x, h, hxy⟩
  refine ⟨i.val, j.val, hij, Nat.le_of_lt_succ j.isLt, ?_⟩
  intro a ha
  exact phase_bin _ _ hH (congrArg Fin.val (congrFun he ⟨a, ha⟩))

end Green9
