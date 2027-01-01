import Green9.Basic

/-!
# Discarding vertices with too few good partners

This is the deterministic step between choosing a neighborhood and
counting walks through it.
-/
namespace Green9
open Finset

theorem popular_vertices {G : Type} [DecidableEq G] (U : Finset G)
    (w : G → G → ℝ) (γ : ℝ)
    (hfew : (((U ×ˢ U).filter fun z => w z.1 z.2 < γ).card : ℝ) ≤
      (U.card : ℝ)^2 / 16) :
    ∃ X : Finset G, X ⊆ U ∧ 3 * (U.card : ℝ) / 4 ≤ X.card ∧
      ∀ x ∈ X, ∀ y ∈ X, (U.card : ℝ) / 2 ≤
        ((U.filter fun z => γ ≤ w x z ∧ γ ≤ w y z).card : ℝ) := by
  let bad (x : G) := U.filter fun z => w x z < γ
  let R := U.filter fun x => (U.card : ℝ) / 4 < (bad x).card
  have hrs : R ⊆ U := filter_subset _ _
  have cnt : (∑ x ∈ U, ((bad x).card : ℝ)) ≤ (U.card : ℝ)^2 / 16 := by
    refine le_trans (le_of_eq ?_) hfew
    unfold bad
    simp only [← sum_boole, sum_product]
  have too : (R.card : ℝ) ≤ (U.card : ℝ) / 4 := by
    by_cases h : U.card = 0
    · have h' := card_le_card hrs
      simp only [h, nonpos_iff_eq_zero] at h'
      simp [h, h']
    have hh : (0 : ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero h
    have hr : R.card * ((U.card : ℝ)/4) ≤ (U.card : ℝ)^2 / 16 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum (g := fun x => ((bad x).card : ℝ))
        (fun x hx => (mem_filter.mp hx).2.le)).trans
        ((sum_le_sum_of_subset_of_nonneg hrs (fun _ _ _ => by positivity)).trans cnt)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < U.card by exact hh)
    nlinarith
  refine ⟨U \ R, sdiff_subset, ?_, ?_⟩
  · have hc := card_le_card hrs
    rw [card_sdiff hrs, Nat.cast_sub hc]
    linarith
  have hb (x) (hx : x ∈ U \ R) : ((bad x).card : ℝ) ≤ U.card / 4 := by
    apply le_of_not_gt
    intro hbad
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hbad⟩)
  intro x hx y hy
  let T := U.filter fun z => γ ≤ w x z ∧ γ ≤ w y z
  have sub : U ⊆ T ∪ (bad x ∪ bad y) := by
    intro z hz
    by_cases h : γ ≤ w x z ∧ γ ≤ w y z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    push_neg at h
    apply mem_union_right
    by_cases h' : γ ≤ w x z
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h h'⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,lt_of_not_ge h'⟩)
  have hc : (U.card : ℝ) ≤ T.card + (((bad x).card : ℝ) + (bad y).card) := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  change (U.card : ℝ) / 2 ≤ (T.card : ℝ)
  linarith [hb x hx, hb y hy]

end Green9
