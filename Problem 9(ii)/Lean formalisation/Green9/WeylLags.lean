import Green9.DefectIteration

/-!
# Differencing a bounded exponential sum

The length of the correlation at lag h is N-h. Using its true length
keeps the argument independent of the cyclic modulus.
-/
namespace Green9.Weyl
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

def lag (f : ℕ → ℂ) (N h : ℕ) :=
  ∑ j ∈ range (N-h), f (j+h) * conj (f j)

private lemma triangle_sum (g : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ h ∈ range N, ∑ j ∈ range (N-h), g j (j+h)) =
      ∑ j ∈ range N, ∑ k ∈ range N, if j ≤ k then g j k else 0 := by
  have hex (h : ℕ) : (range (N-h)) = (range N).filter (fun j => j+h < N) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  simp only [hex,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun h _ => j+h) ?_ ?_ ?_ ?_
  · intro h hh
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hh).2,Nat.le_add_right j h⟩
  · intro h _ h' _ he
    exact Nat.add_left_cancel he
  · intro k hk
    simp only [mem_filter,mem_range] at hk
    exact ⟨k-j,by simp only [mem_filter,mem_range]; omega,Nat.add_sub_of_le hk.2⟩
  · intro h _
    rfl

theorem square_sum (f : ℕ → ℂ) (N : ℕ) :
    ‖∑ j ∈ range N, f j‖^2 ≤ 2 * ∑ h ∈ range N, ‖lag f N h‖ := by
  let g (j k : ℕ) := (f k * conj (f j)).re
  let v (j k : ℕ) := if j ≤ k then g j k else 0
  have eq : ‖∑ j ∈ range N, f j‖^2 = ∑ j ∈ range N, ∑ k ∈ range N, g j k := by
    rw [← Complex.normSq_eq_norm_sq]
    suffices h : (∑ j ∈ range N, ∑ k ∈ range N, g j k) =
        ((∑ k ∈ range N, f k) * conj (∑ j ∈ range N, f j)).re by
      rw [h,Complex.mul_conj,Complex.ofReal_re]
    simp only [g,map_sum,mul_sum,sum_mul,Complex.re_sum]
  have hv (j k : ℕ) : g j k ≤ v j k + v k j := by
    have hsym : g j k = g k j := by
      simp only [g,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    rcases lt_trichotomy j k with h|rfl|h
    · simp [v,h.le,not_le_of_gt h]
    · have hpos : 0 ≤ g j j := by
        simp only [g,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
        exact sq_nonneg _
      simpa only [v,le_refl,if_true] using le_add_of_nonneg_right (a := g j j) hpos
    · simp [v,h.le,not_le_of_gt h,hsym]
  have ht : (∑ h ∈ range N, (lag f N h).re) = ∑ j ∈ range N, ∑ k ∈ range N, v j k := by
    simpa only [lag,Complex.re_sum,g,v] using triangle_sum g N
  rw [eq]
  calc
    _ ≤ ∑ j ∈ range N, ∑ k ∈ range N, (v j k + v k j) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => hv j k
    _ = 2 * ∑ h ∈ range N, (lag f N h).re := by
      simp only [sum_add_distrib,ht,two_mul]
      congr 1
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun h _ =>
      (le_abs_self _).trans (Complex.abs_re_le_norm _)) (by norm_num)

lemma lag_bound {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (N h : ℕ) :
    ‖lag f N h‖ ≤ ((N-h : ℕ) : ℝ) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq
  · simp
  intro i _
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

def goodLags (f : ℕ → ℂ) (N : ℕ) (K : ℝ) :=
  (range N).filter (fun h => (N:ℝ) ≤ K^4 * ‖lag f N h‖)

theorem goodLags_card {f : ℕ → ℂ} {N : ℕ} {K : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hN : 0 < N) (hK : 2 ≤ K)
    (h : (N:ℝ) ≤ K * ‖∑ j ∈ range N, f j‖) :
    (N:ℝ) ≤ K^4 * (goodLags f N K).card := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hk : 0 < K := by linarith
  have he : (N:ℝ)^2 ≤ K^2 * (2 * ∑ j ∈ range N, ‖lag f N j‖) := by
    refine (pow_le_pow_left₀ hn.le h 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (square_sum f N) (sq_nonneg _)
  have hl (j : ℕ) : K^4 * ‖lag f N j‖ ≤ N +
      if (N:ℝ) ≤ K^4 * ‖lag f N j‖ then K^4 * N else 0 := by
    split
    · have h' : ‖lag f N j‖ ≤ (N:ℝ) :=
        (lag_bound hf N j).trans (by exact_mod_cast Nat.sub_le N j)
      exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ K^4)).trans (le_add_of_nonneg_left hn.le)
    · rw [add_zero]
      exact le_of_not_ge (by assumption)
  have hl' := sum_le_sum (s := range N) fun j _ => hl j
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul] at hl'
  change K^4 * _ ≤ (N:ℝ)*N + ((goodLags f N K).card:ℝ) * (K^4*N) at hl'
  have hfour : 4 ≤ K^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(N:ℝ))
  linarith only [mul_le_mul_of_nonneg_right hfour (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left he (sq_nonneg K),hl']

end
end Green9.Weyl
