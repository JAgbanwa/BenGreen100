import Green9.APFit

/-!
# Transport of a simultaneous partition

An injective affine map preserves the number of points in every child
and the sum of absolute errors.
-/
namespace Green9
open Finset

theorem APFit.map {ι : Type} {T : ι → ℕ → ℝ} {a q l L : ℕ} {ε : ℝ}
    (hq : 0 < q) (h : APFit (range l) (fun i t => T i (a+q*t)) L ε) :
    APFit (progression a q l) T L ε := by
  let φ (x : ℕ) := a+q*x
  have hi : Function.Injective φ := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  have he (u d m : ℕ) :
      progression (φ u) (q*d) m = (progression u d m).image φ := by
    unfold progression
    rw [image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply, φ]
    ring
  have hp : progression a q l = (range l).image φ := by
    simpa only [range_progression, φ, Nat.mul_zero, add_zero, Nat.mul_one] using he 0 1 l
  obtain ⟨κ,hκ,u,d,m,b,hsub,hcover,herr⟩ := h
  refine ⟨κ,hκ,fun i => φ (u i),fun i => q*d i,m,b,?_,?_,?_⟩
  · intro j
    refine ⟨Nat.mul_pos hq (hsub j).1,(hsub j).2.1,?_⟩
    rw [he,hp]
    exact image_subset_image (hsub j).2.2
  · intro x hx
    rw [hp] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,huniq⟩ := hcover y hy
    refine ⟨j,?_,?_⟩
    · change φ y ∈ progression (φ (u j)) (q*d j) (m j)
      rw [he]
      exact mem_image_of_mem _ hj
    intro k hk
    rw [he] at hk
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hk
    exact huniq k (hi hv' ▸ hv)
  · intro i
    simp only [he,hp,card_image_of_injective _ hi,sum_image hi.injOn]
    exact herr i

end Green9
