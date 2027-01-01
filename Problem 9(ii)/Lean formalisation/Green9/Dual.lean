import Green9.Transfer

/-!
A family of tests for the fourth cube average. For a fixed input
the dual function averages all vertices of a cube except its base.
-/
namespace Green9
noncomputable section
open scoped BigOperators
open Finset
variable {p : ℕ} [NeZero p]

def dual (p : ℕ) [NeZero p] : ℕ → (ZMod p → ℝ) → ZMod p → ℝ
  | 0, _ => fun _ => 1
  | n+1, f => fun x => 𝔼 h, f (x+h) * dual p n (fun y => f y * f (y+h)) x

theorem cube_pairing (n : ℕ) (f : ZMod p → ℝ) :
    cube p n f = 𝔼 x, f x * dual p n f x := by
  induction n generalizing f with
  | zero => simp [cube, dual]
  | succ n ih =>
    rw [cube]
    simp only [ih, dual, mul_expect, mul_assoc]
    rw [expect_comm]

theorem dual_le_one (n : ℕ) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∀ x, |dual p n f x| ≤ 1 := by
  induction n generalizing f with
  | zero => simp [dual]
  | succ n ih =>
    intro x
    rw [dual]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro h _
    rw [abs_mul]
    have hd := ih (f := fun y => f y * f (y+h)) (by
      intro y
      rw [abs_mul]
      exact mul_le_one₀ (hf y) (abs_nonneg _) (hf (y+h))) x
    exact mul_le_one₀ (hf _) (abs_nonneg _) hd

theorem cube_scale (n : ℕ) (a : ℝ) (f : ZMod p → ℝ) :
    cube p n (fun x => a * f x) = a^(2^n) * cube p n f := by
  induction n generalizing a f with
  | zero => simp [cube, mul_expect]
  | succ n ih =>
    rw [cube, cube, mul_expect]
    apply expect_congr rfl
    intro h _
    rw [show (fun x => a * f x * (a * f (x+h))) =
        (fun x => a^2 * (f x * f (x+h))) by funext x; ring]
    rw [ih, pow_succ' (2 : ℕ), pow_mul]

def dualTests (p : ℕ) [NeZero p] : Set (ZMod p → ℝ) :=
  {t | ∃ u : ZMod p → ℝ, (∀ x, |u x| ≤ 1) ∧ t = dual p 4 u}

theorem dualTests_bound (t : ZMod p → ℝ) (ht : t ∈ dualTests p) :
    ∀ x, |t x| ≤ 1 := by
  obtain ⟨u, hu, rfl⟩ := ht
  exact dual_le_one 4 hu

/-- Duality applied to the normalized residual, with explicit loss B^15. -/
theorem dual_detect (v : ZMod p → ℝ) {B δ : ℝ} (hb : 0 < B)
    (hv : ∀ x, |v x| ≤ B)
    (hc : ∀ t ∈ dualTests p, |𝔼 x, v x * t x| ≤ δ) :
    cube p 4 v ≤ B^15 * δ := by
  let u := fun x => v x / B
  have hu : ∀ x, |u x| ≤ 1 := by
    intro x
    dsimp [u]
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul]
    exact hv x
  have he : v = fun x => B * u x := by
    funext x
    exact (mul_div_cancel₀ _ hb.ne').symm
  have hvd := (le_abs_self _).trans (hc (dual p 4 u) ⟨u, hu, rfl⟩)
  rw [he] at hvd ⊢
  rw [cube_scale, cube_pairing]
  simp only [mul_assoc, ← mul_expect] at hvd
  calc
    _ = B^15 * (B * (𝔼 x, u x * dual p 4 u x)) := by norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hvd (by positivity)

end
end Green9
