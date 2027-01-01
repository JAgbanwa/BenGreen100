import Green9.Neighborhood
import Green9.Popular
import Green9.Walks
import Green9.CorrelationPairs
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Extracting a structured subset of a large Fourier spectrum

A dense relation of popular differences implies a subset with few
differences by counting length-four walks. The Gram matrix estimate
supplies that relation independently on every slice of the spectrum.
-/
namespace Green9
open Finset
open scoped Pointwise

/-- A form of the Balog–Szemerédi–Gowers bound with explicit constants.
All sizes are unnormalized. -/
theorem extract_differences {G : Type} [AddCommGroup G] [DecidableEq G]
    (E S : Finset G) (β : ℝ) (hb : 0 < β) (hb1 : β ≤ 1) (hne : E.Nonempty)
    (hedge : β * (E.card : ℝ)^2 ≤ (((E ×ˢ E).filter fun z => z.1 - z.2 ∈ S).card : ℝ)) :
    ∃ X : Finset G, X ⊆ E ∧ β * (E.card : ℝ) / 4 ≤ X.card ∧
      ((X-X).card : ℝ) * (β^9 * (E.card : ℝ)^3) ≤ 4000000 * (S.card : ℝ)^4 := by
  obtain ⟨U,hu,huc,hfew⟩ := dense_neighborhood E S β hb hb1 hne hedge
  let w (x z : G) : ℝ := ((E.filter fun a => x - a ∈ S ∧ z - a ∈ S).card : ℝ)
  let γ := β^4 / 1000 * (E.card : ℝ)
  obtain ⟨X,hx,hxc,hgood⟩ := popular_vertices U w γ hfew
  have hw := walk_bound E S U X γ (by unfold γ; positivity) hgood
  refine ⟨X,hx.trans hu,by linarith [show (0:ℝ) ≤ U.card by positivity],?_⟩
  have hc : β * (E.card : ℝ) / 4 ≤ U.card / 2 := by linarith
  calc
    _ = 4000000 * (((X-X).card : ℝ) * (β * (E.card : ℝ) / 4 * γ^2)) := by
      unfold γ
      ring
    _ ≤ 4000000 * (((X-X).card : ℝ) * (U.card / 2 * γ^2)) := by gcongr
    _ ≤ _ := by gcongr

/-- A hereditary quantitative restriction on an arbitrary subset of a
slice. The bound is useful when the slice has size comparable to p. -/
def StructuredSlice {p : ℕ} (η : ℝ) (T : Finset (ZMod p × ZMod p)) : Prop :=
  ∀ E ⊆ T, E.Nonempty →
    ∃ X : Finset (ZMod p × ZMod p), X ⊆ E ∧
      η^2 * (E.card : ℝ) / 8 ≤ X.card ∧
      ((X-X).card : ℝ) * (η^34 * (E.card : ℝ)^3) ≤ 2^40 * (p : ℝ)^4 ∧
      (X+X).card * X.card ≤ (X-X).card ^ 2

theorem structured_slice {p : ℕ} [NeZero p] (F B : ZMod p → ℝ) {η : ℝ}
    (T : Finset (ZMod p × ZMod p)) (hη : 0 < η) (hη1 : η ≤ 1)
    (hF : ∀ x, |F x| ≤ 1) (hB : ∀ x, |B x| ≤ 1)
    (hT : ∀ z ∈ T, η ≤ ‖coeff (fun x => F x * B (x + z.1)) z.2‖) :
    StructuredSlice η T := by
  intro E he hne
  obtain ⟨S,hS,hedge⟩ := many_differences_in_small_set F B η E hη hF hB
    (fun z hz => hT z (he hz))
  obtain ⟨X,hx,hs,hb⟩ := extract_differences E S (η^2 / 2) (by positivity)
    (by nlinarith) hne hedge
  refine ⟨X,hx,by linarith,?_,?_⟩
  · have hh := pow_le_pow_left₀ (by positivity) hS 4
    calc
      _ = 512 * η^16 * (((X-X).card : ℝ) * ((η^2 / 2)^9 * (E.card : ℝ)^3)) := by ring
      _ ≤ 512 * η^16 * (4000000 * (S.card : ℝ)^4) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (512 * 4000000) * ((S.card : ℝ) * η^4)^4 := by ring
      _ ≤ (512 * 4000000) * (4 * (p : ℝ))^4 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [sq]
    exact ruzsa_triangle_inequality_add_sub_sub X X X

end Green9
