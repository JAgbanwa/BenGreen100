import Green9.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting walks between prescribed endpoints

An ordered walk x, a, z, b, y determines four elements of S. Their
alternating sum is x - y. For fixed endpoints the four elements
determine the walk, so each difference consumes its own disjoint
share of the ordered quadruples of S.
-/

namespace Green9
open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]

private def alternating (t : G × G × G × G) : G :=
  t.1 - t.2.1 + t.2.2.1 - t.2.2.2

private def commonForWalk (E S : Finset G) (x z : G) : Finset G :=
  E.filter fun a => x - a ∈ S ∧ z - a ∈ S

private lemma fixed_endpoints (E S V : Finset G) (x y : G) :
    (∑ z ∈ V, (commonForWalk E S x z).card * (commonForWalk E S y z).card) ≤
      ((S ×ˢ (S ×ˢ (S ×ˢ S))).filter (fun t => alternating t = x - y)).card := by
  let W : Finset (Σ _ : G, G × G) :=
    V.sigma (fun z => commonForWalk E S x z ×ˢ commonForWalk E S y z)
  have hc : W.card = ∑ z ∈ V, (commonForWalk E S x z).card * (commonForWalk E S y z).card := by
    simp only [W, card_sigma, card_product]
  rw [← hc]
  apply card_le_card_of_injOn (fun t : (Σ _ : G, G × G) =>
    (x - t.2.1, t.1 - t.2.1, t.1 - t.2.2, y - t.2.2))
  · rintro ⟨z, a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_sigma.mp h).2
    obtain ⟨ha₁, ha₂⟩ := (mem_filter.mp ha).2
    obtain ⟨hb₁, hb₂⟩ := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha₁, mem_product.mpr ⟨ha₂,
      mem_product.mpr ⟨hb₂, hb₁⟩⟩⟩, ?_⟩
    change x - a - (z - a) + (z - b) - (y - b) = x - y
    abel
  · rintro ⟨z, a, b⟩ _ ⟨z', a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h
    have ha : a = a' := sub_right_inj.mp h.1
    have hb : b = b' := sub_right_inj.mp h.2.2.2
    subst a'
    subst b'
    have hz : z = z' := sub_left_inj.mp h.2.1
    subst z'
    rfl

/-- A common-neighbor lower bound gives an upper bound on the number
of differences. The threshold γ may be a nonintegral real number. -/
theorem walk_bound {G : Type} [AddCommGroup G] [DecidableEq G]
    (E S U X : Finset G) (γ : ℝ) (hg : 0 ≤ γ)
    (hgood : ∀ x ∈ X, ∀ y ∈ X, (U.card : ℝ) / 2 ≤
      ((U.filter fun z =>
        γ ≤ ((E.filter fun a => x - a ∈ S ∧ z - a ∈ S).card : ℝ) ∧
        γ ≤ ((E.filter fun a => y - a ∈ S ∧ z - a ∈ S).card : ℝ)).card : ℝ)) :
    ((X - X).card : ℝ) * ((U.card : ℝ) / 2 * γ^2) ≤ (S.card : ℝ)^4 := by
  let Q := S ×ˢ (S ×ˢ (S ×ˢ S))
  have hl (d : G) (hd : d ∈ X - X) :
      (U.card : ℝ) / 2 * γ^2 ≤ ((Q.filter fun t => alternating t = d).card : ℝ) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    let V := U.filter fun z => γ ≤ ((commonForWalk E S x z).card : ℝ) ∧
      γ ≤ ((commonForWalk E S y z).card : ℝ)
    have hV : (U.card : ℝ) / 2 ≤ V.card := hgood x hx y hy
    calc
      _ ≤ (V.card : ℝ) * γ^2 := mul_le_mul_of_nonneg_right hV (sq_nonneg _)
      _ = ∑ _z ∈ V, γ^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ V, ((commonForWalk E S x z).card : ℝ) * ((commonForWalk E S y z).card : ℝ) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨h₁, h₂⟩ := (mem_filter.mp hz).2
        rw [sq]
        exact mul_le_mul h₁ h₂ hg (hg.trans h₁)
      _ ≤ _ := by
        exact_mod_cast fixed_endpoints E S V x y
  have ht : ∑ d ∈ X - X, (Q.filter fun t => alternating t = d).card ≤ Q.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  calc
    _ = ∑ _d ∈ X - X, (U.card : ℝ) / 2 * γ^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ X - X, ((Q.filter fun t => alternating t = d).card : ℝ) :=
      sum_le_sum hl
    _ ≤ (Q.card : ℝ) := by exact_mod_cast ht
    _ = (S.card : ℝ)^4 := by
      simp only [Q, card_product, Nat.cast_mul]
      ring

end Green9
