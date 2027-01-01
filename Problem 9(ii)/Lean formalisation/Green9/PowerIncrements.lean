import Green9.SimultaneousStep

/-!
# Controlling cross terms in square and cube increments

A common small linear phase controls the cross term of a square.
For a cube we use small linear and quadratic phases together.
-/

namespace Green9
variable {p : ℕ} [NeZero p]

private theorem scaled_phase_bound {x : ZMod p} {δ : ℝ} (hd : 0 ≤ δ)
    (hx : phaseErr x ≤ δ) {n N : ℕ} (hn : n ≤ N) :
    phaseErr ((n : ZMod p) * x) ≤ (N : ℝ) * δ :=
  (phaseErr_nat_mul n x).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd))

theorem square_increment (S : Finset (ZMod p)) (M H : ℕ) (hH : 16 ≤ H) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ H^S.card ∧ ∀ x ≤ M, ∀ a ∈ S,
      phaseErr (((↑(x+t) : ZMod p)^2 * a) - ((x : ZMod p)^2*a + (t : ZMod p)^2*a)) ≤
        (2*(M:ℝ))*(32/(H:ℝ)) := by
  obtain ⟨t, ht, hu, hs⟩ := character_step S hH
  refine ⟨t, ht, hu, ?_⟩
  intro x hx a ha
  have he : phaseErr ((t : ZMod p) * a) ≤ 32 / (H : ℝ) := hs a ha
  have hb := scaled_phase_bound (by positivity) he (Nat.mul_le_mul_left 2 hx)
  push_cast at hb ⊢
  exact le_trans (le_of_eq (congrArg phaseErr (by ring))) hb

theorem cube_increment (S : Finset (ZMod p)) (M t : ℕ) (δ : ℝ) (hd : 0 ≤ δ)
    (h₁ : ∀ a ∈ S, phaseErr ((t : ZMod p)*a) ≤ δ)
    (h₂ : ∀ a ∈ S, phaseErr ((t : ZMod p)^2*a) ≤ δ) :
    ∀ x ≤ M, ∀ a ∈ S, phaseErr (((↑(x+t) : ZMod p)^3*a) -
      ((x : ZMod p)^3*a + (t : ZMod p)^3*a)) ≤ (3*(M:ℝ)^2 + 3*M)*δ := by
  intro x hx a ha
  have hlin := scaled_phase_bound hd (h₁ a ha) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hx 2))
  have hsqr := scaled_phase_bound hd (h₂ a ha) (Nat.mul_le_mul_left 3 hx)
  push_cast at hlin hsqr ⊢
  rw [add_mul]
  refine le_trans (le_of_eq (congrArg phaseErr ?_))
    ((phaseErr_add _ _).trans (add_le_add hlin hsqr))
  ring

end Green9
