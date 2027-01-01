import Green9.ComplexSeries

/-!
# Embedding a short correlation into a cyclic group

The second factor is extended by zero. The first is evaluated at the
canonical representative, which remains in range for every relevant
translate. The change in the averaging denominator gives a factor four.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem pad_correlation (M : ℕ) [NeZero (4*M)] (hM : 0 < M) (A B : ℕ → ℂ)
    (ha : ∀ t, ‖A t‖ ≤ 1) (hb : ∀ t, ‖B t‖ ≤ 1) :
    ∃ U V : ZMod (4*M) → ℂ, (∀ x, ‖U x‖ ≤ 1) ∧ (∀ x, ‖V x‖ ≤ 1) ∧
      ∀ t : ℕ, t < 2*M →
        (𝔼 j : Fin M, A (t+j.val) * B j.val) =
        (4:ℂ) * (𝔼 y, U ((t : ZMod (4*M))+y) * V y) := by
  let U (x : ZMod (4*M)) := A x.val
  let V (x : ZMod (4*M)) := if x.val < M then B x.val else 0
  let e (j : Fin M) : ZMod (4*M) := j.val
  have he (j : Fin M) : (e j).val = j.val :=
    ZMod.val_natCast_of_lt (by omega)
  have hinj : Function.Injective e := by
    intro i j h
    exact Fin.ext ((he i).symm.trans ((congrArg ZMod.val h).trans (he j)))
  refine ⟨U,V,fun x => ha x.val,?_,?_⟩
  · intro x
    unfold V
    split
    · exact hb _
    · simp
  intro t ht
  have hs : ∑ j : Fin M, A (t+j.val) * B j.val =
      ∑ y, U ((t : ZMod (4*M))+y) * V y := by
    apply Fintype.sum_of_injective e hinj
    · intro y hy
      have hy' : ¬ y.val < M := fun h => hy ⟨⟨y.val,h⟩,ZMod.natCast_zmod_val _⟩
      simp only [V, if_neg hy', mul_zero]
    · intro j
      have hx : ((t : ZMod (4*M)) + e j).val = t+j.val := by
        unfold e
        rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
      simp only [U,V,he,hx,if_pos j.isLt]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin,ZMod.card,hs,Nat.cast_mul,Nat.cast_ofNat]
  have h : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

end Green9
