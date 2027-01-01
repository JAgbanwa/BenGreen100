import Green9.PowerHits

/-! # Explicit costs for simultaneous recurrence -/
namespace Green9
noncomputable section

def resolution (n : ℕ) (ε : ℝ) : ℕ := 100 + n + ⌈((n:ℝ)+1)/ε⌉₊
def pivotBound (n K : ℕ) : ℕ := (K^(20*(n+1)))^40000
def hitBound (n : ℕ) (ε : ℝ) : ℕ :=
  (pivotBound n (resolution n ε))^(14*(n+1))

def share (ε A : ℝ) := ε / (A+1)
def height (ε A : ℝ) := ⌈A*32/ε⌉₊ + 16

theorem share_spec {ε A : ℝ} (he : 0 < ε) (ha : 0 ≤ A) :
    0 < share ε A ∧ A * share ε A ≤ ε := by
  unfold share
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem height_spec {ε A : ℝ} (he : 0 < ε) :
    16 ≤ height ε A ∧ A * (32/(height ε A:ℝ)) ≤ ε := by
  refine ⟨Nat.le_add_left _ _,?_⟩
  have hh : A*32/ε ≤ (height ε A:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  rw [← mul_div_assoc,div_le_iff₀ (by unfold height; positivity),mul_comm ε]
  exact (div_le_iff₀ he).mp hh

end
end Green9
