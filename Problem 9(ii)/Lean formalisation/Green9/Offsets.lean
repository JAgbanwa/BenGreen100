import Green9.Basic

namespace Green9
open Finset

/-- All functions with at most B offsets from a given representative can use the
same list of popular offsets, with at most a 1/Z fraction of exceptions. -/
theorem common_offsets {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (E : G → Finset G) (φ : G → G) (D B Z : ℕ) (hB : 0 < B) (hZ : 0 < Z)
    (hE : ∀ k, (E k).card ≤ D) :
    ∃ P : Finset G, P.card ≤ D * B * Z ∧ ∀ (f : G → G) (U : Finset G),
      (∀ k ∈ U, f k ∈ E k) → (univ.image (f - φ)).card ≤ B →
      Z * (U.filter (fun k => f k - φ k ∉ P)).card ≤ Fintype.card G := by
  let n := Fintype.card G
  let C (c : G) := univ.filter (fun k => c + φ k ∈ E k)
  let P := univ.filter (fun c => n ≤ B * Z * (C c).card)
  have hc : ∑ c, (C c).card ≤ n * D := by
    have he (c : G) : (C c).card = ∑ k, if c + φ k ∈ E k then 1 else 0 := by
      simp only [C, sum_boole, Nat.cast_id]
    simp_rw [he]
    rw [sum_comm]
    calc
      _ ≤ ∑ _k : G, D := by
        apply sum_le_sum
        intro k _
        rw [sum_boole, Nat.cast_id]
        apply le_trans _ (hE k)
        apply card_le_card_of_injOn (fun c => c + φ k)
        · exact fun _ h => (mem_filter.mp h).2
        · exact fun _ _ _ _ h => add_right_cancel h
      _ = _ := by simp [n]
  refine ⟨P, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos : 0 < n)
    calc
      _ = ∑ _c ∈ P, n := by simp [n, Nat.mul_comm]
      _ ≤ ∑ c ∈ P, B * Z * (C c).card :=
        sum_le_sum fun c h => (mem_filter.mp h).2
      _ ≤ ∑ c, B * Z * (C c).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = B * Z * ∑ c, (C c).card := (mul_sum _ _ _).symm
      _ ≤ B * Z * (n * D) := mul_le_mul_of_nonneg_left hc (Nat.mul_pos hB hZ).le
      _ = _ := by ring
  · intro f U hf hr
    let T := univ.image (f - φ) \ P
    have hT : T.card ≤ B := (card_le_card sdiff_subset).trans hr
    have hrare (c : G) (hc' : c ∈ T) : B * Z * (C c).card ≤ n :=
      (lt_of_not_ge fun h => (mem_sdiff.mp hc').2
        (mem_filter.mpr ⟨mem_univ _, h⟩)).le
    have hsub : U.filter (fun k => f k - φ k ∉ P) ⊆ T.biUnion C := by
      intro k hk
      obtain ⟨hkU, hkP⟩ := mem_filter.mp hk
      have ht : f k - φ k ∈ T := mem_sdiff.mpr
        ⟨mem_image_of_mem (f - φ) (mem_univ k), hkP⟩
      exact mem_biUnion.mpr ⟨_, ht, mem_filter.mpr
        ⟨mem_univ _, by simpa only [sub_add_cancel] using hf k hkU⟩⟩
    apply Nat.le_of_mul_le_mul_left _ hB
    rw [← mul_assoc]
    calc
      _ ≤ B * Z * (∑ c ∈ T, (C c).card) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ c ∈ T, B * Z * (C c).card := mul_sum _ _ _
      _ ≤ ∑ _c ∈ T, n := sum_le_sum hrare
      _ = T.card * n := by simp
      _ ≤ B * n := Nat.mul_le_mul_right _ hT

end Green9
