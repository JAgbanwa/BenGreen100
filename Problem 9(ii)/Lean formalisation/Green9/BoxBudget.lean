import Green9.SimultaneousBoxes

namespace Green9

/-- Maximum amplification of the original radius in the last dilation. -/
noncomputable def amp (R N : ℕ) : ℝ :=
  (R:ℝ)*(1 + 3*((R*N:ℕ):ℝ) + 3*((R*N:ℕ):ℝ)*((R*N:ℕ):ℝ))

theorem amp_nonneg (R N : ℕ) : 0 ≤ amp R N := by
  unfold amp
  positivity

theorem dilation_budget {R N B H r m t u : ℕ} {ε η ξ ζ : ℝ}
    (hr : r ≤ R) (hm : m ≤ B) (ht : t ≤ N) (hu : u ≤ N)
    (hζ : 0 ≤ ζ) (hz : ζ ≤ ξ) (hη : 0 ≤ η)
    (h₁ : (N:ℝ)*N*η ≤ ε/2)
    (h₂ : (amp R N * 2 * ((R*N:ℕ):ℝ))*ξ ≤ ε/4)
    (h₃ : (amp R N * 2 * ((B:ℝ)*B*((R*N:ℕ):ℝ) + 2*B))*(32/(H:ℝ)) ≤ ε/4) :
    (r:ℝ)*((1+3*((r*t:ℕ):ℝ)+3*((r*t:ℕ):ℝ)*((r*u:ℕ):ℝ))*boxRadius m (R*N) H ζ) +
      (t:ℝ)*u*η ≤ ε := by
  have hξ := hζ.trans hz
  have ha : (r:ℝ)*(1+3*((r*t:ℕ):ℝ)+3*((r*t:ℕ):ℝ)*((r*u:ℕ):ℝ)) ≤ amp R N := by
    unfold amp
    gcongr
  have hb : boxRadius m (R*N) H ζ ≤ boxRadius B (R*N) H ξ := by
    unfold boxRadius variation
    gcongr
  have hrad : 0 ≤ boxRadius m (R*N) H ζ := by
    unfold boxRadius variation
    positivity
  rw [← mul_assoc]
  calc
    _ ≤ amp R N * boxRadius B (R*N) H ξ + (N:ℝ)*N*η :=
      add_le_add (mul_le_mul ha hb hrad (amp_nonneg _ _)) (by gcongr)
    _ = (amp R N * 2 * ((R*N:ℕ):ℝ))*ξ +
        (amp R N * 2 * ((B:ℝ)*B*((R*N:ℕ):ℝ) + 2*B))*(32/(H:ℝ)) + (N:ℝ)*N*η := by
      unfold boxRadius variation
      ring
    _ ≤ ε := by linarith only [h₁, h₂, h₃]

end Green9
