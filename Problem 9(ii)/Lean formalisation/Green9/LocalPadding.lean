import Green9.LocalForm
import Green9.ShortCorrelation

/-!
# Padding the local three-input form

The coefficient is supported on the original square of offsets. All
three inputs are then read below the modulus, and the two averaging
denominators change by a factor of eight each.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem local_padding (M : ℕ) [NeZero (8*M)] (hM : 0 < M) (T : ℕ → ℝ)
    (ht : LocalForm M T) :
    ∃ (F G H : ZMod (8*M) → ℂ) (c : ZMod (8*M) → ZMod (8*M) → ℂ),
      (∀ x, ‖F x‖ ≤ 1) ∧ (∀ x, ‖G x‖ ≤ 1) ∧ (∀ x, ‖H x‖ ≤ 1) ∧
      (∀ w y, ‖c w y‖ ≤ 1) ∧ ∀ t : ℕ, t < M → T t = 64 *
        (𝔼 w, G ((t:ZMod (8*M))+w) *
          (𝔼 y, (F ((t:ZMod (8*M))+y) * H ((t:ZMod (8*M))+y+w))*c w y)).re := by
  obtain ⟨A,B,C,d,hA,hB,hC,hd,hT⟩ := ht
  let F (x : ZMod (8*M)) := A x.val
  let G (x : ZMod (8*M)) := B x.val
  let H (x : ZMod (8*M)) := C x.val
  let c (w y : ZMod (8*M)) := if y.val < M ∧ w.val < M then d y.val w.val else 0
  let e (z : Fin M × Fin M) : ZMod (8*M) × ZMod (8*M) := (z.1.val,z.2.val)
  have he (j : Fin M) : (j.val : ZMod (8*M)).val = j.val :=
    ZMod.val_natCast_of_lt (by omega)
  have hinj : Function.Injective e := by
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext ((he i.1).symm.trans ((congrArg ZMod.val h₁).trans (he j.1))))
      (Fin.ext ((he i.2).symm.trans ((congrArg ZMod.val h₂).trans (he j.2))))
  refine ⟨F,G,H,c,fun x => hA _,fun x => hB _,fun x => hC _,?_,?_⟩
  · intro w y
    unfold c
    split
    · exact hd _ _
    · simp
  intro t ht'
  let X (z : ZMod (8*M) × ZMod (8*M)) :=
    G (t+z.2) * ((F (t+z.1) * H (t+z.1+z.2))*c z.2 z.1)
  have hx : (𝔼 w, G ((t:ZMod (8*M))+w) *
        (𝔼 y, (F ((t:ZMod (8*M))+y)*H ((t:ZMod (8*M))+y+w))*c w y)) = 𝔼 z, X z := by
    rw [← univ_product_univ, expect_product, expect_comm]
    simp only [X,mul_expect]
  have hs : ∑ z : Fin M × Fin M, (A (t+z.1.val) *
      (B (t+z.2.val) * C (t+z.1.val+z.2.val)) * d z.1.val z.2.val).re =
      ∑ z, (X z).re := by
    apply Fintype.sum_of_injective e hinj
    · intro z hz
      have hh : ¬ (z.1.val < M ∧ z.2.val < M) := by
        intro h
        exact hz ⟨(⟨z.1.val,h.1⟩,⟨z.2.val,h.2⟩),Prod.ext (ZMod.natCast_zmod_val _)
          (ZMod.natCast_zmod_val _)⟩
      simp only [X,c,if_neg hh,mul_zero,Complex.zero_re]
    · intro z
      have hu (j : Fin M) : ((t:ZMod (8*M))+j.val).val = t+j.val := by
        rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
      have hv : ((t:ZMod (8*M))+z.1.val+z.2.val).val = t+z.1.val+z.2.val := by
        rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
      simp only [X,e,F,G,H,c,he,hu,hv,if_pos (And.intro z.1.isLt z.2.isLt)]
      congr 1
      ring
  rw [hT,window,hx,Complex.re_expect,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,ZMod.card,hs]
  push_cast
  field_simp
  ring

end Green9
