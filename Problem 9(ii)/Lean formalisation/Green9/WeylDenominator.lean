import Green9.DefectIteration

/-!
# Pigeonholing a common denominator among many lags
-/
namespace Green9.Weyl
open Finset
open scoped BigOperators
noncomputable section

theorem shared_denominator {N : ℕ} {D E : ℝ} (T : Finset ℕ) (H : ℕ → Finset ℕ)
    (hD : 1 ≤ D) (hE : 0 ≤ E) (hd : (N:ℝ) ≤ E * T.card)
    (h : ∀ j ∈ T, ∃ b : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ D ∧ j ∈ H b) :
    ∃ b : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ D ∧ (N:ℝ) ≤ (D * E) * (H b).card := by
  let B := Icc 1 ⌊D⌋₊
  have hn : (0:ℝ) ≤ D := zero_le_one.trans hD
  have hB : B.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa)⟩⟩
  have hb (b : ℕ) (ha : b ∈ B) : (b:ℝ) ≤ D :=
    (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le hn)
  have hc : (B.card:ℝ) ≤ D := by
    simpa only [B,Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le hn
  have hsub : T ⊆ B.biUnion H := by
    intro j hj
    obtain ⟨b,hb₁,hb₂,hj'⟩ := h j hj
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb₁,Nat.le_floor hb₂⟩,hj'⟩
  have hsize : (T.card : ℝ) ≤ ∑ b ∈ B, ((H b).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  by_contra ht
  have hstrict (b : ℕ) (ha : b ∈ B) : (D * E) * (H b).card < (N:ℝ) :=
    lt_of_not_ge (fun hh => ht ⟨b,(mem_Icc.mp ha).1,hb b ha,hh⟩)
  have hs := sum_lt_sum_of_nonempty hB hstrict
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hs
  have hh : (N:ℝ) ≤ E * ∑ b ∈ B, ((H b).card:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left hsize hE)
  rw [mul_assoc] at hs
  exact (not_le_of_gt hs) ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    (mul_le_mul_of_nonneg_left hh hn))

end
end Green9.Weyl
