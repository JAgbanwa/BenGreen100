import Green9.Corrections

/-!
# Mixed differences and exceptional rectangles

Each missing entry can affect at most four rectangles with given side
increments. Away from those rectangles the row and column extensions
give the same mixed difference.
-/

namespace Green9
open Finset

section Differences
variable {G : Type} [AddCommGroup G]

def mixed (R : G → G → G) (x y h k : G) : G :=
  R (h+x) (k+y) + R h k - (R (h+x) k + R h (k+y))

theorem mixed_add_left (R : G → G → G) (x x' y h k : G) :
    mixed R (x+x') y h k = mixed R x y h k + mixed R x' y (h+x) k := by
  simp only [mixed, add_assoc]
  abel

theorem mixed_add_right (R : G → G → G) (x y y' h k : G) :
    mixed R x (y+y') h k = mixed R x y h k + mixed R x y' h (k+y) := by
  simp only [mixed, add_assoc]
  abel

end Differences

section Rectangles
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem translated_disagreements (A : G → Finset G) (R C : G → G → G)
    (x y : G) (hag : AgreeOn A R C) :
    (univ.filter fun z : G × G => R (z.1+x) (z.2+y) ≠ C (z.2+y) (z.1+x)).card ≤
      ∑ h, (univ \ A h).card := by
  calc
    _ ≤ (univ.filter fun z : G × G => z.2 ∈ univ \ A z.1).card := by
      apply card_le_card_of_injOn (fun z : G × G => (z.1+x, z.2+y))
      · intro z hz
        exact mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _,
          fun ha => (mem_filter.mp hz).2 (hag _ _ ha)⟩⟩
      · intro a _ b _ he
        exact Prod.ext (add_right_cancel (congrArg Prod.fst he))
          (add_right_cancel (congrArg Prod.snd he))
    _ = ∑ z : G × G, if z.2 ∈ univ \ A z.1 then (1 : ℕ) else 0 := by simp only [sum_boole, Nat.cast_id]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]

/-- Count rectangles where the extensions disagree at one or more corners. -/
theorem rectangle_exceptions (A : G → Finset G) (R C : G → G → G)
    (x y : G) {L : ℕ} (hag : AgreeOn A R C)
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2) :
    L * (univ.filter fun z : G × G =>
      R (z.1+x) (z.2+y) ≠ C (z.2+y) (z.1+x) ∨ R z.1 z.2 ≠ C z.2 z.1 ∨
      R (z.1+x) z.2 ≠ C z.2 (z.1+x) ∨ R z.1 (z.2+y) ≠ C (z.2+y) z.1).card ≤
      40 * (Fintype.card G)^2 := by
  let T (a b : G) := univ.filter fun z : G × G => R (z.1+a) (z.2+b) ≠ C (z.2+b) (z.1+a)
  let n := ∑ h, (univ \ A h).card
  have ht (a b : G) : (T a b).card ≤ n := translated_disagreements A R C a b hag
  have hu : (T x y ∪ (T 0 0 ∪ (T x 0 ∪ T 0 y))).card ≤ n + (n + (n + n)) :=
    (card_union_le _ _).trans (Nat.add_le_add (ht x y)
      ((card_union_le _ _).trans (Nat.add_le_add (ht 0 0)
        ((card_union_le _ _).trans (Nat.add_le_add (ht x 0) (ht 0 y))))))
  refine le_trans (Nat.mul_le_mul_left L ((card_le_card ?_).trans hu)) ?_
  · intro z hz
    simpa [T] using hz
  · rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    unfold n
    omega

end Rectangles

/-- After multiplying by any scalar, the mixed differences of the two
extensions can still differ only on exceptional rectangles. -/
theorem mixed_agree {G : Type} [Fintype G] [CommRing G] [DecidableEq G]
    (A : G → Finset G) (R C : G → G → G) (x y q : G) {L : ℕ}
    (hag : AgreeOn A R C)
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2) :
    L * (univ.filter (fun z : G × G =>
      q * mixed R x y z.1 z.2 ≠ q * mixed C y x z.2 z.1)).card ≤
      40 * (Fintype.card G)^2 := by
  refine le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) (rectangle_exceptions A R C x y hag hm)
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! h
  apply (mem_filter.mp hz).2
  rw [mixed, mixed, h.1, h.2.1, h.2.2.1, h.2.2.2, add_comm (C z.2 (z.1 + x))]

end Green9
