import Green9.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Sumset bounds for extending graphs

The Plünnecke–Ruzsa estimate controls the iterated difference sets of a
set with small doubling. A cover by translates of its difference set then
bounds the doubling of any extension between the set and the cover.
-/

namespace Green9
open Finset
open scoped Pointwise

/-- The Plünnecke–Ruzsa bound expressed with a real doubling parameter. -/
theorem iterated_bound {G : Type} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {D : ℝ} (ha : A.Nonempty)
    (hd : ((A+A).card : ℝ) ≤ D * A.card) (m n : ℕ) :
    (((m • A) - (n • A)).card : ℝ) ≤ D^(m+n) * A.card := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hratio := (div_le_iff₀ hp).mpr hd
  have hpr := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha A m n)
  simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hpr
  exact hpr.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _) hp.le)

/-- If B contains A and lies inside at most L translates of A−A, the
doubling parameter of B is at most L²D⁴. -/
theorem lifted_doubling {G : Type} [AddCommGroup G] [DecidableEq G]
    {A B W : Finset G} {D L : ℝ} (ha : A.Nonempty)
    (hd : ((A+A).card : ℝ) ≤ D * A.card) (hw : (W.card : ℝ) ≤ L)
    (hb : B ⊆ W + (A-A)) (hab : A ⊆ B) :
    ((B+B).card : ℝ) ≤ (L^2 * D^4) * B.card := by
  have hsum : (A-A) + (A-A) ⊆ (2 • A) - (2 • A) := by
    rw [two_nsmul]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨u+s, mem_add.mpr ⟨u, hu, s, hs, rfl⟩,
      v+t, mem_add.mpr ⟨v, hv, t, ht, rfl⟩, (sub_add_sub_comm u v s t).symm⟩
  have hsub : B+B ⊆ (W+W) + ((2 • A) - (2 • A)) := by
    refine (add_subset_add hb hb).trans ?_
    rw [add_add_add_comm W (A-A) W (A-A)]
    exact add_subset_add (Subset.refl _) hsum
  have hww : ((W+W).card : ℝ) ≤ L^2 := by
    calc
      _ ≤ (W.card : ℝ) * W.card := by exact_mod_cast card_add_le
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_left₀ (by positivity) hw _
  have hdiff : (((2 • A) - (2 • A)).card : ℝ) ≤ D^4 * B.card :=
    (iterated_bound ha hd 2 2).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_card hab) (show 0 ≤ D^4 by positivity))
  calc
    _ ≤ ((W+W).card : ℝ) * ((2 • A) - (2 • A)).card := by
      exact_mod_cast (card_le_card hsub).trans card_add_le
    _ ≤ L^2 * (D^4 * B.card) := mul_le_mul hww hdiff (by positivity) (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end Green9
