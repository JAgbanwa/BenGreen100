import Green9.QuadControl
import Green9.PopularDifferences
import Green9.Rectangles
import Green9.Concentration

/-!
# Comparing mixed differences using four-row templates

For a good pair of rows the difference of the two rectangles is a
translated difference of the associated four-row sum. Both endpoints
must lie in its domain and avoid the exceptional offsets.
-/

namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

def Compared (R : ZMod p → ZMod p → ZMod p) (L : ℕ) (q x y : ZMod p) (d : ℝ) : Prop :=
  L * (∑ z : ZMod p × ZMod p,
    (phaseBad (fun h k => q * mixed R x y h k) d z.1 z.2).card) ≤ 402*p^3

private theorem endpoint_exceptions (U D : Finset (ZMod p))
    (f g : ZMod p → ZMod p) (y : ZMod p) {L : ℕ}
    (ho : L * (U.filter fun k => f k - g k ∉ D).card ≤ p) (B : Finset (ZMod p))
    (hb : ∀ k ∈ B, f k - g k ∈ D → f (k+y) - g (k+y) ∈ D → False) :
    L * B.card ≤ 2 * (L * (univ \ U).card + p) := by
  let V := U.filter fun k => f k - g k ∈ D
  have hc : (univ \ V).card ≤ (univ \ U).card + (U.filter fun k => f k - g k ∉ D).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro k hk
    by_cases h : k ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨h, fun ht =>
        (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨h, ht⟩)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  have hs : B ⊆ univ.filter (fun k : ZMod p => k ∉ V ∨ k+y ∉ V) := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    exact hb k hk (mem_filter.mp h.1).2 (mem_filter.mp h.2).2
  have hc' := Nat.mul_le_mul_left L hc
  rw [Nat.mul_add] at hc'
  apply (Nat.mul_le_mul_left L ((card_le_card hs).trans (translate_avoid V y))).trans
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 2 (hc'.trans (Nat.add_le_add_left ho _))

theorem quad_comparison (A : ZMod p → Finset (ZMod p)) (R : ZMod p → ZMod p → ZMod p)
    {L : ℕ} (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card (ZMod p))^2)
    (T : Finset (Quad A)) (D : Finset (ZMod p))
    (hf : ∀ j ∈ T, fourFiber (quadF R j) 0 ⊆ D)
    (ho : ∀ i : Quad A, ∃ j ∈ T, L * ((quadU i).filter fun k =>
      quadF R i k - quadF R j k ∉ D).card ≤ p)
    (q x : ZMod p) (m u : ℕ) (δ η d : ℝ)
    (hd : ∀ a ∈ D, phaseErr (q * a) ≤ δ)
    (hη : ∀ j ∈ T, phaseErr ((m : ZMod p)^2 * q * (quadF R j q - quadF R j 0)) ≤ η)
    (hbound : (u : ℝ)*η + m*(m:ℝ)*u*δ + 2*m*δ ≤ d) :
    Compared R L ((m : ZMod p)*q) x ((m : ZMod p)*q*u) d := by
  let r := (m : ZMod p)*q
  let y := r*u
  let W := fun h k => r * mixed R x y h k
  refine (popular_differences A x hm (phaseBad W d) ?_).trans_eq (by rw [ZMod.card])
  intro a b hab
  let i : Quad A := ⟨(a+x,b,a,b+x), by change a+x+b = a+(b+x); abel, goodPair_overlap hab⟩
  obtain ⟨j, hj, hij⟩ := ho i
  rw [ZMod.card]
  refine endpoint_exceptions (quadU i) D (quadF R i) (quadF R j) y hij _ ?_
  intro k hk hk₀ hk₁
  have he : W a k - W b k = r * (quadF R i (k+y) - quadF R i k) := by
    unfold W
    rw [← mul_sub]
    congr 1
    simp only [mixed, quadF, i, Pi.sub_apply, Pi.add_apply]
    abel
  have hl := (mem_filter.mp hk).2
  rw [he] at hl
  exact (not_lt.mpr ((template_variation D (quadF R i) (quadF R j) q m u k δ η hd
    (hf j hj) (hη j hj) hk₀ hk₁).trans hbound)) hl

end Green9
