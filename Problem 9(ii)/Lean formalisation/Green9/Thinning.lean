import Green9.Basic

/-!
# Removing sparse rows

Delete every row whose size is below the threshold |G| / (2B).
The surviving rows retain at least half the original entries.
-/

namespace Green9
open Finset

theorem thin_rows {G : Type} [Fintype G] [DecidableEq G]
    (E : Finset (G × G)) (B : ℕ) (hb : 1 ≤ B)
    (hd : (Fintype.card G)^2 ≤ B * E.card) :
    ∃ A : G → Finset G, (∀ a k, k ∈ A a → (a,k) ∈ E) ∧
      (Fintype.card G)^2 ≤ (2*B) * (∑ a, (A a).card) ∧
      ∀ a, (A a).Nonempty → Fintype.card G ≤ (2*B) * (A a).card := by
  let R (a : G) := univ.filter (fun k => (a,k) ∈ E)
  let A (a : G) := if Fintype.card G ≤ (2*B) * (R a).card then R a else ∅
  have hcount : ∑ a, (R a).card = E.card := by
    calc
      _ = ∑ a, ∑ k, if (a,k) ∈ E then (1 : ℕ) else 0 := by
        simp only [R, sum_boole, Nat.cast_id]
      _ = _ := by
        rw [← Fintype.sum_prod_type' (fun a k => if (a,k) ∈ E then (1 : ℕ) else 0)]
        simp
  have hrow (a : G) : (2*B) * (R a).card ≤ (2*B) * (A a).card + Fintype.card G := by
    unfold A
    split
    · exact Nat.le_add_right _ _
    · rename_i h
      exact (le_of_not_ge h).trans (Nat.le_add_left _ _)
  have hloss := sum_le_sum (s := univ) (fun a _ => hrow a)
  rw [← mul_sum, hcount, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
    card_univ, ← sq] at hloss
  have hhalf : E.card ≤ 2 * ∑ a, (A a).card := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [hloss, hd]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a k hk
    unfold A at hk
    split at hk
    · exact (mem_filter.mp hk).2
    · simp at hk
  · rw [mul_comm 2 B, mul_assoc]
    exact hd.trans (Nat.mul_le_mul_left B hhalf)
  · intro a ha
    unfold A at ha ⊢
    split
    · assumption
    · rename_i h
      simp [h] at ha

end Green9
