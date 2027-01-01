import Green9.Phase

/-!
# Iterating a uniform additive defect

We measure phase errors by chordal distance on the unit circle.
Adding phases costs at most the sum of their errors. Thus a uniform
bound on the additive defect controls an arbitrary number of steps,
and the linear part after rescaling has a quadratic coefficient.
-/

namespace Green9
variable {p : ℕ} [NeZero p]

noncomputable def phaseErr (x : ZMod p) : ℝ := ‖ZMod.stdAddChar x - 1‖

@[simp] theorem phaseErr_zero : phaseErr (0 : ZMod p) = 0 := by
  simp [phaseErr]

theorem phaseErr_sub_eq (x y : ZMod p) :
    phaseErr (x-y) = ‖ZMod.stdAddChar x - ZMod.stdAddChar y‖ := by
  have he : ZMod.stdAddChar x = ZMod.stdAddChar (x-y) * ZMod.stdAddChar y := by
    rw [← AddChar.map_add_eq_mul, sub_add_cancel]
  unfold phaseErr
  conv_rhs => rw [he, ← sub_one_mul, norm_mul, AddChar.norm_apply, mul_one]

theorem phaseErr_add (x y : ZMod p) : phaseErr (x+y) ≤ phaseErr x + phaseErr y := by
  calc
    _ ≤ ‖ZMod.stdAddChar (x+y) - ZMod.stdAddChar y‖ + phaseErr y :=
      by simpa only [dist_eq_norm, phaseErr] using
        dist_triangle (ZMod.stdAddChar (x+y)) (ZMod.stdAddChar y) (1 : ℂ)
    _ = _ := by rw [← phaseErr_sub_eq, add_sub_cancel_right]

@[simp] theorem phaseErr_neg (x : ZMod p) : phaseErr (-x) = phaseErr x := by
  rw [← zero_sub x, phaseErr_sub_eq, norm_sub_rev]
  simp [phaseErr]

theorem phaseErr_sub (x y : ZMod p) : phaseErr (x-y) ≤ phaseErr x + phaseErr y := by
  simpa only [sub_eq_add_neg, phaseErr_neg] using phaseErr_add x (-y)

theorem phaseErr_nat_mul (m : ℕ) (x : ZMod p) :
    phaseErr ((m : ZMod p) * x) ≤ (m : ℝ) * phaseErr x := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact (phaseErr_add _ _).trans (add_le_add ih le_rfl)

theorem defect_iteration (f : ZMod p → ZMod p) (q : ZMod p) (δ : ℝ)
    (hd : ∀ a b, phaseErr (q * (f (a+b) + f 0 - (f a + f b))) ≤ δ)
    (m u : ℕ) (k : ZMod p) :
    phaseErr (((m : ZMod p)*q) * (f (k + (↑m*q)*↑u) - f k)) ≤
      (u : ℝ) * phaseErr ((↑m : ZMod p)^2 * q * (f q - f 0)) + m*(m : ℝ)*u*δ := by
  let E (n : ℕ) := q * (f (k + n*q) - f k) - n*q*(f q - f 0)
  have he (n : ℕ) : phaseErr (E n) ≤ n * δ := by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      have hstep : E (n+1) =
          E n + q * (f (k+n*q+q) + f 0 - (f (k+n*q) + f q)) := by
        unfold E
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc k]
        ring
      rw [hstep, Nat.cast_succ, add_mul, one_mul]
      exact (phaseErr_add _ _).trans (add_le_add ih (hd _ _))
  let z := (m : ZMod p)^2 * q * (f q - f 0)
  have hsplit : (↑m*q) * (f (k + (↑m*q)*↑u) - f k) = ↑u * z + ↑m * E (m*u) := by
    unfold E z
    rw [Nat.cast_mul, show (↑m*q)*↑u = (↑m*↑u)*q by ring]
    ring
  rw [hsplit]
  refine (phaseErr_add _ _).trans (add_le_add (phaseErr_nat_mul u z) ?_)
  calc
    _ ≤ (m : ℝ) * phaseErr (E (m*u)) := phaseErr_nat_mul _ _
    _ ≤ (m : ℝ) * (((m*u : ℕ) : ℝ) * δ) := mul_le_mul_of_nonneg_left (he _) (Nat.cast_nonneg _)
    _ = _ := by rw [Nat.cast_mul]; ring

end Green9
