import Green9.SimultaneousPowers
import Green9.UniformHits

/-!
# Uniform simultaneous recurrence for squares and cubes

The bound here is uniform over the modulus. Its construction iterates an
increment bound along a finite chain. No polynomial growth in the inverse
tolerance is asserted.
-/
namespace Green9
open Finset

theorem error_share {ε A : ℝ} (he : 0 < ε) (ha : 0 ≤ A) :
    ∃ η : ℝ, 0 < η ∧ A*η ≤ ε := by
  refine ⟨ε/(A+1),by positivity,?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem error_height {ε A : ℝ} (he : 0 < ε) (_ha : 0 ≤ A) :
    ∃ H : ℕ, 16 ≤ H ∧ A*(32/(H:ℝ)) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (A*32/ε)
  refine ⟨n+16,by omega,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hn' := (div_lt_iff₀ he).mp hn
  push_cast
  linarith

theorem square_hits (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ maxPhase S t 2 ≤ ε :=
  uniform_hits 2 n (by decide) (uniform_square_increment n) ε he

theorem cube_hits (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ maxPhase S t 3 ≤ ε := by
  apply uniform_hits 3 n (by decide) _ ε he
  intro δ hd M
  obtain ⟨η,hη,hb⟩ := error_share hd (by positivity : 0 ≤ 3*(M:ℝ)^2 + 3*M)
  obtain ⟨B,hB⟩ := linear_square n η hη (square_hits n η hη)
  refine ⟨B,?_⟩
  intro p hp S hs
  obtain ⟨t,ht,ht',h₁,h₂⟩ := hB S hs
  exact ⟨t,ht,ht',fun x hx a ha =>
    (cube_increment S M t η hη.le h₁ h₂ x hx a ha).trans hb⟩

end Green9
