import Green9.Templates

/-!
# Fourfold graph bounds for patched functions

Every patched graph point differs from an original graph point by
one of at most |U| |V| translations. A signed sum of four points
therefore requires at most the fourth power of that many translates.
-/

namespace Green9
open Finset

theorem patch_bound {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (f g : G → G) (U V : Finset G) {M : ℕ}
    (hf : (graphFourfold f).card ≤ M * Fintype.card G)
    (hg : ∀ x, ∃ t ∈ U, ∃ a ∈ V, g x = f (x+t) + a) :
    (graphFourfold g).card ≤ (U.card * V.card)^4 * M * Fintype.card G := by
  let T := U ×ˢ V
  let A := T ×ˢ (T ×ˢ (T ×ˢ (T ×ˢ graphFourfold f)))
  let shift (z : G × G) := (-z.1, z.2)
  let B := A.image fun z => shift z.1 + shift z.2.1 -
    (shift z.2.2.1 + shift z.2.2.2.1) + z.2.2.2.2
  have hsub : graphFourfold g ⊆ B := by
    intro z hz
    obtain ⟨⟨a,b,c,d⟩, _, rfl⟩ := mem_image.mp hz
    obtain ⟨t, ht, i, hi, ha⟩ := hg a
    obtain ⟨u, hu, j, hj, hb⟩ := hg b
    obtain ⟨v, hv, k, hk, hc⟩ := hg c
    obtain ⟨w, hw, l, hl, hd⟩ := hg d
    let y := (a+t + (b+u) - (c+v + (d+w)), f (a+t) + f (b+u) - (f (c+v) + f (d+w)))
    have hy : y ∈ graphFourfold f :=
      mem_image.mpr ⟨(a+t,b+u,c+v,d+w), mem_univ _, rfl⟩
    refine mem_image.mpr ⟨((t,i),(u,j),(v,k),(w,l),y), ?_, ?_⟩
    · simp only [A, T, mem_product]
      exact ⟨⟨ht,hi⟩,⟨hu,hj⟩,⟨hv,hk⟩,⟨hw,hl⟩,hy⟩
    · apply Prod.ext <;> simp only [shift, y, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, ha, hb, hc, hd] <;> abel
  calc
    _ ≤ B.card := card_le_card hsub
    _ ≤ A.card := card_image_le
    _ = (U.card * V.card)^4 * (graphFourfold f).card := by
      simp only [A, T, card_product]
      ring
    _ ≤ _ := by rw [mul_assoc _ M]; exact Nat.mul_le_mul_left _ hf

theorem zero_fourfold {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] :
    (graphFourfold (fun _ : G => (0 : G))).card ≤ Fintype.card G := by
  have hsub : graphFourfold (fun _ : G => (0 : G)) ⊆ univ ×ˢ ({0} : Finset G) := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    simp
  exact (card_le_card hsub).trans_eq (by simp)

end Green9
