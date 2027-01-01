import Green9.DefectIteration
import Green9.Fourier

/-!
# From a frequency graph to ordinary correlations

Translate the uniform shift by q times a short index. The assumed phase
bound allows the slope to be fixed at each base. The resulting phase is
absorbed into the two inputs of a translated correlation.
-/

namespace Green9
noncomputable section
open scoped BigOperators
open Finset

variable {p : ℕ} [NeZero p]

def lineMean (G d : ZMod p → ℂ) (r : ZMod p → ZMod p) (x : ZMod p) : ℂ :=
  𝔼 w, G (x+w) * d w * ZMod.stdAddChar (x*r w)

theorem line_correlation (G d : ZMod p → ℂ) (r : ZMod p → ZMod p)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hd : ∀ x, ‖d x‖ ≤ 1)
    (q x : ZMod p) (M : ℕ) (hM : 0 < M) (δ : ℝ)
    (hf : ∀ b (j : ℕ), j < M → phaseErr (q * (r (b+q*j)-r b)) ≤ δ) :
    ∃ A B : ZMod p → ℕ → ℂ, (∀ b t, ‖A b t‖ ≤ 1) ∧ (∀ b j, ‖B b j‖ ≤ 1) ∧
      ∀ t : ℕ, ‖lineMean G d r (x+q*(t:ZMod p)) -
        (𝔼 b, 𝔼 j : Fin M, A b (t+j.val) * B b j.val)‖ ≤ (t:ℝ)*δ := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let A (b : ZMod p) (u : ℕ) := G (x+b+q*u) * ZMod.stdAddChar (q*(u:ZMod p)*r b)
  let B (b : ZMod p) (j : ℕ) := d (b+q*j) *
    ZMod.stdAddChar (x*r (b+q*j) - q*(j:ZMod p)*r b)
  refine ⟨A,B,?_,?_,?_⟩
  · intro b u
    rw [show A b u = _ from rfl, norm_mul, norm_char, mul_one]
    exact hg _
  · intro b j
    rw [show B b j = _ from rfl, norm_mul, norm_char, mul_one]
    exact hd _
  intro t
  let F (w : ZMod p) := G (x+q*(t:ZMod p)+w) * d w * ZMod.stdAddChar ((x+q*(t:ZMod p))*r w)
  have he : lineMean G d r (x+q*(t:ZMod p)) = 𝔼 b, 𝔼 j : Fin M, F (b+q*(j.val:ZMod p)) := by
    rw [expect_comm]
    symm
    apply Eq.trans _ (Fintype.expect_const (ι := Fin M) (lineMean G d r (x+q*(t:ZMod p))))
    apply expect_congr rfl
    intro j _
    exact Fintype.expect_equiv (Equiv.addRight (q*(j.val:ZMod p))) _ F (fun _ => rfl)
  rw [he, ← expect_sub_distrib]
  refine (complex_expect_norm _).trans (expect_le univ_nonempty ?_)
  intro b _
  rw [← expect_sub_distrib]
  refine (complex_expect_norm _).trans (expect_le univ_nonempty ?_)
  intro j _
  let w := b+q*(j.val:ZMod p)
  have hc : A b (t+j.val) * B b j.val =
      G (x+q*(t:ZMod p)+w) * d w * ZMod.stdAddChar (x*r w + q*(t:ZMod p)*r b) := by
    have hu : x+b+q*((t+j.val:ℕ):ZMod p) = x+q*(t:ZMod p)+w := by
      unfold w
      push_cast
      ring
    have hv : ZMod.stdAddChar (x*r w + q*(t:ZMod p)*r b) =
        ZMod.stdAddChar (q*((t+j.val:ℕ):ZMod p)*r b) *
        ZMod.stdAddChar (x*r w - q*(j.val:ZMod p)*r b) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    unfold A B
    rw [hu, hv]
    unfold w
    ring
  have hh : (x+q*(t:ZMod p))*r w - (x*r w + q*(t:ZMod p)*r b) =
      (t:ZMod p) * (q * (r w - r b)) := by ring
  rw [hc]
  change ‖F w - _‖ ≤ _
  unfold F
  rw [← mul_sub, norm_mul, norm_mul, ← phaseErr_sub_eq, hh]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (hg _) (norm_nonneg _) (hd _))).trans
      ((phaseErr_nat_mul t _).trans (mul_le_mul_of_nonneg_left (hf b j.val j.isLt)
        (Nat.cast_nonneg _)))

end
end Green9
