import Green9.Basic

/-!
# Pruning small rows and columns

Charge each occupied row or column a fixed cost τ. For a subset
maximizing the edge count minus the total charge, deleting any
nonempty row or column must lose at least τ edges.
-/

namespace Green9
open Finset

variable {α : Type} [DecidableEq α]

/-- Number of entries in row i. -/
def degree (D : Finset (α × α)) (i : α) : ℕ :=
  (D.filter (fun z => z.1 = i)).card

/-- Transpose the incidence set to exchange rows and columns. -/
def swapSet (D : Finset (α × α)) : Finset (α × α) := D.image Prod.swap

theorem swapSet_card (D : Finset (α × α)) : (swapSet D).card = D.card :=
  card_image_of_injective D Prod.swap_injective

theorem swapSet_invol (D : Finset (α × α)) : swapSet (swapSet D) = D := by
  simp [swapSet, image_image, Function.comp_def]

theorem swapSet_mono {D E : Finset (α × α)} (h : D ⊆ E) : swapSet D ⊆ swapSet E :=
  image_subset_image h

private def rows (D : Finset (α × α)) : Finset α := D.image Prod.fst

private def score (τ : ℝ) (D : Finset (α × α)) : ℝ :=
  (D.card : ℝ) - τ * ((rows D).card + ((rows (swapSet D)).card : ℝ))

private theorem score_swap (τ : ℝ) (D : Finset (α × α)) :
    score τ (swapSet D) = score τ D := by
  rw [score, score, swapSet_card, swapSet_invol, add_comm]

private theorem degree_lower {τ : ℝ} (ht : 0 ≤ τ) (U : Finset (α × α))
    (hmax : ∀ V ⊆ U, score τ V ≤ score τ U) (i : α) :
    degree U i = 0 ∨ τ ≤ degree U i := by
  by_cases hz : degree U i = 0
  · exact Or.inl hz
  right
  obtain ⟨z, hz'⟩ := card_pos.mp (Nat.pos_of_ne_zero hz :
    0 < (U.filter (fun z => z.1 = i)).card)
  have hi : i ∈ rows U :=
    mem_image.mpr ⟨z, (mem_filter.mp hz').1, (mem_filter.mp hz').2⟩
  let V := U.filter fun z => z.1 ≠ i
  have hsub : V ⊆ U := filter_subset _ _
  have hrows : rows V ⊆ (rows U).erase i := by
    intro j hj
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2, mem_image_of_mem _ (hsub hw)⟩
  have hrow : (rows V).card + 1 ≤ (rows U).card :=
    (Nat.add_le_add_right (card_le_card hrows) 1).trans_eq (card_erase_add_one hi)
  have hcol : (rows (swapSet V)).card ≤ (rows (swapSet U)).card :=
    card_le_card (image_subset_image (swapSet_mono hsub))
  have hcount : degree U i + V.card = U.card :=
    filter_card_add_filter_neg_card_eq_card (s := U) (fun z => z.1 = i)
  have hrow' : ((rows V).card : ℝ) + 1 ≤ (rows U).card := by exact_mod_cast hrow
  have hcol' : ((rows (swapSet V)).card : ℝ) ≤ (rows (swapSet U)).card :=
    Nat.cast_le.mpr hcol
  have hcount' : (degree U i : ℝ) + V.card = U.card := by exact_mod_cast hcount
  have hscore := hmax V hsub
  unfold score at hscore
  linarith only [hscore, hcount', mul_le_mul_of_nonneg_left hrow' ht,
    mul_le_mul_of_nonneg_left hcol' ht]

/-- Remove at most 2τ times the side length in entries, retaining a
subset where every occupied row and column has degree at least τ. -/
theorem prune [Fintype α] (D : Finset (α × α)) (τ : ℝ) (ht : 0 ≤ τ) :
    ∃ U : Finset (α × α), U ⊆ D ∧ (D.card : ℝ) - 2*τ*Fintype.card α ≤ U.card ∧
      (∀ i, degree U i = 0 ∨ τ ≤ degree U i) ∧
      (∀ i, degree (swapSet U) i = 0 ∨ τ ≤ degree (swapSet U) i) := by
  have hne : D.powerset.Nonempty := ⟨D, mem_powerset_self D⟩
  obtain ⟨U, hU, hmax⟩ := exists_max_image D.powerset (score τ) hne
  have hsub := mem_powerset.mp hU
  have hlocal (V : Finset (α × α)) (hV : V ⊆ U) : score τ V ≤ score τ U :=
    hmax V (mem_powerset.mpr (hV.trans hsub))
  refine ⟨U, hsub, ?_, degree_lower ht U hlocal, degree_lower ht (swapSet U) ?_⟩
  · have hrow : ((rows D).card : ℝ) ≤ Fintype.card α := Nat.cast_le.mpr (card_le_univ _)
    have hcol : ((rows (swapSet D)).card : ℝ) ≤ Fintype.card α :=
      Nat.cast_le.mpr (card_le_univ _)
    have hd := hmax D (mem_powerset_self D)
    have hu : 0 ≤ τ * ((rows U).card + ((rows (swapSet U)).card : ℝ)) := by positivity
    unfold score at hd
    linarith only [hd, hu, mul_le_mul_of_nonneg_left (add_le_add hrow hcol) ht]
  · intro V hV
    have hs := swapSet_mono hV
    rw [swapSet_invol] at hs
    rw [score_swap, ← score_swap τ V]
    exact hlocal _ hs

end Green9
