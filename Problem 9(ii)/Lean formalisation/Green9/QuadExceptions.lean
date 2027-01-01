import Green9.Corrections

namespace Green9
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def goodRow (A : G → Finset G) (h : G) : Prop :=
  8 * (univ \ A h).card ≤ Fintype.card G

instance (A : G → Finset G) (h : G) : Decidable (goodRow A h) := by
  unfold goodRow
  infer_instance

def goodPair (A : G → Finset G) (x h h' : G) : Prop :=
  goodRow A (h + x) ∧ goodRow A h' ∧ goodRow A h ∧ goodRow A (h' + x)

instance (A : G → Finset G) (x h h' : G) : Decidable (goodPair A x h h') := by
  unfold goodPair goodRow
  infer_instance

private def sumFour (f : G → ℕ) (x : G) (z : G × G) : ℕ :=
  f (z.1 + x) + f z.2 + f z.1 + f (z.2 + x)

omit [DecidableEq G] in
private theorem quadruple_sum (f : G → ℕ) (x : G) :
    ∑ z, sumFour f x z = 4 * Fintype.card G * ∑ h, f h := by
  have hs : ∑ h, f (h + x) = ∑ h, f h := Equiv.sum_comp (Equiv.addRight x) f
  simp only [Fintype.sum_prod_type, sumFour, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, ← mul_sum, hs]
  ring

private theorem four_holes_bound (A : G → Finset G) (x : G) {L : ℕ}
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2) :
    L * (∑ z, sumFour (fun h => (univ \ A h).card) x z) ≤ 40 * (Fintype.card G)^3 := by
  rw [quadruple_sum, mul_left_comm]
  exact (Nat.mul_le_mul_left _ hm).trans (by ring_nf; exact le_rfl)

private theorem four_union (A : G → Finset G) (x : G) (z : G × G) :
    (univ \ (A (z.1 + x) ∩ A z.2 ∩ A z.1 ∩ A (z.2 + x))).card ≤
      sumFour (fun h => (univ \ A h).card) x z := by
  have hu (s t : Finset G) :
      (univ \ (s ∩ t)).card ≤ (univ \ s).card + (univ \ t).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro k hk
    obtain ⟨h, h'⟩ := mem_sdiff.mp hk
    by_cases hs : k ∈ s
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, fun ht => h' (mem_inter.mpr ⟨hs, ht⟩)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hs⟩)
  exact (hu _ _).trans (Nat.add_le_add_right
    ((hu _ _).trans (Nat.add_le_add_right (hu _ _) _)) _)

theorem goodPair_overlap {A : G → Finset G} {x h h' : G} (hp : goodPair A x h h') :
    Fintype.card G ≤ 2 * (A (h + x) ∩ A h' ∩ A h ∩ A (h' + x)).card := by
  have hu := four_union A x (h, h')
  have ht := card_sdiff_add_card_eq_card
    (subset_univ (A (h + x) ∩ A h' ∩ A h ∩ A (h' + x)))
  rw [card_univ] at ht
  simp only [sumFour] at hu
  unfold goodPair goodRow at hp
  omega

/-- Uniform in the shift, a bound for the total missing entries in the four rows. -/
theorem quad_holes (A : G → Finset G) (x : G) {L : ℕ}
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2) :
    L * (∑ z : G × G, (univ \ (A (z.1+x) ∩ A z.2 ∩ A z.1 ∩ A (z.2+x))).card) ≤
      40 * (Fintype.card G)^3 :=
  (Nat.mul_le_mul_left _ (sum_le_sum fun z _ => four_union A x z)).trans (four_holes_bound A x hm)

/-- Every exceptional pair contributes at least one eighth of the group order
to the sum of the four individual hole counts. -/
theorem quad_exceptions (A : G → Finset G) (x : G) {L : ℕ}
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2) :
    L * (univ.filter fun z : G × G => ¬ goodPair A x z.1 z.2).card ≤
      320 * (Fintype.card G)^2 := by
  let T := univ.filter fun z : G × G => ¬ goodPair A x z.1 z.2
  let f (h : G) := (univ \ A h).card
  have hbad (z : G × G) (hz : z ∈ T) : Fintype.card G ≤ 8 * sumFour f x z := by
    have h := (mem_filter.mp hz).2
    unfold goodPair goodRow at h
    unfold sumFour f
    omega
  have hT : Fintype.card G * T.card ≤ 8 * ∑ z, sumFour f x z := by
    calc
      _ = ∑ _z ∈ T, Fintype.card G := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ T, 8 * sumFour f x z := sum_le_sum hbad
      _ ≤ ∑ z, 8 * sumFour f x z :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := (mul_sum _ _ _).symm
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos : 0 < Fintype.card G)
  calc
    _ = L * (Fintype.card G * T.card) := by rw [mul_left_comm]
    _ ≤ L * (8 * ∑ z, sumFour f x z) := Nat.mul_le_mul_left _ hT
    _ = 8 * (L * ∑ z, sumFour f x z) := mul_left_comm _ _ _
    _ ≤ 8 * (40 * (Fintype.card G)^3) := Nat.mul_le_mul_left _ (four_holes_bound A x hm)
    _ = _ := by ring

end Green9
