import Green9.PowerIncrements

/-!
# Uniform square increments and simultaneous linear and square recurrence

The resolution of the first character approximation depends only on
the tolerance and the largest multiplier used in the next step.
-/

namespace Green9

private theorem choose_resolution (C δ : ℝ) (hd : 0 < δ) :
    ∃ H : ℕ, 16 ≤ H ∧ C * (32 / (H : ℝ)) ≤ δ := by
  obtain ⟨H, hH⟩ := exists_nat_ge (max (16 : ℝ) (C * 32 / δ))
  obtain ⟨hl, hu⟩ := max_le_iff.mp hH
  have hp : (0 : ℝ) < H := lt_of_lt_of_le (by norm_num) hl
  refine ⟨H, by exact_mod_cast hl, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm δ]
  exact (div_le_iff₀ hd).mp hu

theorem uniform_square_increment (n : ℕ) (δ : ℝ) (hd : 0 < δ) (M : ℕ) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ ∀ x ≤ M, ∀ a ∈ S,
        phaseErr (((↑(x+t) : ZMod p)^2*a) - ((x : ZMod p)^2*a + (t : ZMod p)^2*a)) ≤ δ := by
  obtain ⟨H, hH, he⟩ := choose_resolution (2*(M:ℝ)) δ hd
  refine ⟨H^n, ?_⟩
  intro p _ S hS
  obtain ⟨t, ht, hu, hinc⟩ := square_increment S M H hH
  exact ⟨t, ht, hu.trans (Nat.pow_le_pow_right (by omega) hS),
    fun x hx a ha => (hinc x hx a ha).trans he⟩

/-- First choose a multiplier that keeps every linear phase small even
after further multiplication by a bounded square recurrence time. -/
theorem linear_square (n : ℕ) (δ : ℝ) (hd : 0 < δ)
    (hs : ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ maxPhase S t 2 ≤ δ) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧
        (∀ a ∈ S, phaseErr ((t : ZMod p)*a) ≤ δ) ∧
        (∀ a ∈ S, phaseErr ((t : ZMod p)^2*a) ≤ δ) := by
  obtain ⟨B, hB⟩ := hs
  obtain ⟨H, hH, he⟩ := choose_resolution B δ hd
  refine ⟨B * H^n, ?_⟩
  intro p _ S hS
  obtain ⟨q, hq, hu, hchar⟩ := character_step S hH
  let T := S.image (fun a => (q : ZMod p)^2*a)
  obtain ⟨m, hm, hmB, hsq⟩ := hB T (Finset.card_image_le.trans hS)
  refine ⟨m*q, Nat.mul_pos hm hq,
    Nat.mul_le_mul hmB (hu.trans (Nat.pow_le_pow_right (by omega) hS)), ?_, ?_⟩
  · intro a ha
    rw [Nat.cast_mul, mul_assoc]
    refine (phaseErr_nat_mul m _).trans (le_trans ?_ he)
    exact mul_le_mul (by exact_mod_cast hmB) (hchar a ha) (norm_nonneg _) (by positivity)
  · intro a ha
    rw [Nat.cast_mul, mul_pow, mul_assoc]
    exact (le_maxPhase T m 2 (Finset.mem_image_of_mem _ ha)).trans hsq

end Green9
