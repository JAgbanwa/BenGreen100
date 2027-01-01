import Green9.Model
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Projection onto a finite family of averaging cells

The kernels `a i x` encode joint sampling of a cell `i` and a point `x` with
respect to counting measure in `i` and uniform measure in `x`. Cells may
overlap and may have zero mass. The versions with a marginal error charge
the weighted discrepancy of `∑ i, a i x` from one.
-/
namespace Green9
open Finset
open scoped BigOperators
noncomputable section

variable {p m : ℕ} [NeZero p] {ι : Type} [Fintype ι]

/-- Clipping a proposed constant to the unit interval cannot increase its
pointwise error on a test taking values in that interval. -/
private lemma clipTest (t b : ℝ) (ht : |t| ≤ 1) :
    |t - min 1 (max (-1) b)| ≤ |t - b| := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  by_cases hb : b ≤ -1
  · rw [max_eq_left hb, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [abs_of_nonneg (by linarith : 0 ≤ t - (-1)),
      abs_of_nonneg (by linarith : 0 ≤ t - b)]
    linarith
  rw [max_eq_right (le_of_not_ge hb)]
  by_cases hc : 1 ≤ b
  · rw [min_eq_left hc, abs_of_nonpos (by linarith : t - 1 ≤ 0),
      abs_of_nonpos (by linarith : t - b ≤ 0)]
    linarith
  rw [min_eq_right (le_of_not_ge hc)]

private lemma testCell (v W t a : ZMod p → ℝ) (b : ℝ)
    (ht : ∀ x, |t x| ≤ 1) (ha : ∀ x, 0 ≤ a x) (hv : ∀ x, |v x| ≤ W x) :
    |𝔼 x, a x * v x * t x| ≤ (𝔼 x, a x * W x * |t x - b|) + |corr v a| := by
  let c := min 1 (max (-1) b)
  have hc : |c| ≤ 1 :=
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have he : (𝔼 x, a x * v x * t x) =
      (𝔼 x, a x * v x * (t x - c)) + c * corr v a := by
    unfold corr
    rw [mul_expect, ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_expect_le _ _).trans (expect_le_expect ?_)
    intro x _
    rw [abs_mul, abs_mul, abs_of_nonneg (ha x)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hv x) (ha x))
      (clipTest (t x) b (ht x)) (abs_nonneg _)
      (mul_nonneg (ha x) ((abs_nonneg _).trans (hv x)))
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc

/-- Decompose the correlation into local contributions and the error in
the reconstruction of the target function. -/
private lemma testDecomposition (v W t E : ZMod p → ℝ)
    (a V : ι → ZMod p → ℝ) (b : ι → ℝ)
    (ht : ∀ x, |t x| ≤ 1) (ha : ∀ i x, 0 ≤ a i x)
    (hv : ∀ i x, |V i x| ≤ W x)
    (he : ∀ x, |v x - ∑ i, a i x * V i x| ≤ E x) :
    |corr v t| ≤ (𝔼 x, E x) + (∑ i, 𝔼 x, a i x * W x * |t x - b i|) +
      ∑ i, |corr (V i) (a i)| := by
  have hsplit : corr v t =
      (𝔼 x, (v x - ∑ i, a i x * V i x) * t x) +
        ∑ i, 𝔼 x, a i x * V i x * t x := by
    unfold corr
    rw [← expect_sum_comm, ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    rw [← sum_mul]
    ring
  rw [hsplit, add_assoc, ← sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_expect_le _ _).trans (expect_le_expect ?_)
    intro x _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht x)).trans (he x)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    exact testCell (V i) W t (a i) (b i) ht (ha i) (hv i)

private lemma cellConstant (f a : ZMod p → ℝ) (B : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : ∀ x, 0 ≤ a x) (hB : 0 ≤ B)
    (hloc : corr f a ≤ B * (𝔼 x, a x)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧ corr (fun x => f x - c) a = 0 := by
  have hm : 0 ≤ 𝔼 x, a x := expect_nonneg (fun x _ => ha x)
  have hv : 0 ≤ corr f a := expect_nonneg (fun x _ => mul_nonneg (hf x) (ha x))
  rcases hm.eq_or_lt with hz | hp
  · refine ⟨0, le_rfl, hB, ?_⟩
    simp only [sub_zero]
    rw [← hz, mul_zero] at hloc
    exact le_antisymm hloc hv
  · refine ⟨corr f a / (𝔼 x, a x), div_nonneg hv hp.le, (div_le_iff₀ hp).mpr hloc, ?_⟩
    simp only [corr, sub_mul, expect_sub_distrib, ← mul_expect]
    rw [div_mul_cancel₀ _ hp.ne', sub_self]

/-- Simultaneous test approximation, allowing a weighted error in the
point marginal. The cellwise constants can be arbitrary real numbers. -/
theorem projectTestsApprox (f : ZMod p → ℝ) (ts : Fin m → ZMod p → ℝ)
    (a : ι → ZMod p → ℝ) (b : Fin m → ι → ℝ) (B ρ : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ht : ∀ j x, |ts j x| ≤ 1) (ha : ∀ i x, 0 ≤ a i x)
    (hB : 0 ≤ B)
    (hmarg : (𝔼 x, (B + f x) * |1 - ∑ i, a i x|) ≤ ρ/2)
    (hloc : ∀ i, corr f (a i) ≤ B * (𝔼 x, a i x))
    (hosc : ∀ j, (∑ i, 𝔼 x, a i x * (B + f x) * |ts j x - b j i|) ≤ ρ/2) :
    ∃ g : ZMod p → ℝ, (∀ x, |g x| ≤ B) ∧ ∀ j, |corr (f - g) (ts j)| ≤ ρ := by
  choose c hc hcB hz using
    (fun i => cellConstant f (a i) B hf (ha i) hB (hloc i))
  let s (x : ZMod p) := ∑ i, a i x
  let h (x : ZMod p) := ∑ i, a i x * c i
  let g (x : ZMod p) := min B (h x)
  have hn (x) : 0 ≤ h x := sum_nonneg (fun i _ => mul_nonneg (ha i x) (hc i))
  have hs (x) : h x ≤ B * s x := by
    unfold h s
    rw [mul_comm B, sum_mul]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hcB i) (ha i x))
  have hg (x) : |g x| ≤ B := by
    rw [abs_of_nonneg (le_min hB (hn x) : 0 ≤ g x)]
    exact min_le_left _ _
  have hclip (x) : |h x - g x| ≤ B * |1 - s x| := by
    unfold g
    rcases le_total (h x) B with hx | hx
    · rw [min_eq_right hx, sub_self, abs_zero]
      exact mul_nonneg hB (abs_nonneg _)
    · rw [min_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hx)]
      have hh := mul_le_mul_of_nonneg_left (neg_le_abs (1 - s x)) hB
      linarith [hs x]
  have hv (i : ι) (x) : |f x - c i| ≤ B + f x := by
    apply abs_le.mpr
    constructor <;> linarith [hf x, hc i, hcB i]
  have he (x) : |(f - g) x - ∑ i, a i x * (f x - c i)| ≤
      (B + f x) * |1 - s x| := by
    have hh : (f - g) x - ∑ i, a i x * (f x - c i) =
        (h x - g x) + f x * (1 - s x) := by
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, ← sum_mul, h, s]
      ring
    rw [hh, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hclip x) ?_)
    rw [abs_mul, abs_of_nonneg (hf x)]
  refine ⟨g, hg, ?_⟩
  intro j
  have H := testDecomposition (f - g) (fun x => B + f x) (ts j)
    (fun x => (B + f x) * |1 - s x|) a (fun i x => f x - c i) (b j) (ht j) ha hv he
  simp only [hz, abs_zero, sum_const_zero, add_zero, s] at H
  exact H.trans (by linarith [hosc j])

/-- Exact stochastic-kernel specialization. In particular, Jensen or
a minimax theorem is unnecessary once a joint system of cells is given. -/
theorem projectTests (f : ZMod p → ℝ) (ts : Fin m → ZMod p → ℝ)
    (a : ι → ZMod p → ℝ) (b : Fin m → ι → ℝ) (B ρ : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ht : ∀ j x, |ts j x| ≤ 1) (ha : ∀ i x, 0 ≤ a i x)
    (hs : ∀ x, ∑ i, a i x = 1) (hB : 1 ≤ B) (hρ : 0 < ρ)
    (hloc : ∀ i, corr f (a i) ≤ B * (𝔼 x, a i x))
    (hosc : ∀ j, (∑ i, 𝔼 x, a i x * (B + f x) * |ts j x - b j i|) ≤ ρ/2) :
    ∃ g : ZMod p → ℝ, (∀ x, |g x| ≤ B) ∧ ∀ j, |corr (f - g) (ts j)| ≤ ρ := by
  refine projectTestsApprox f ts a b B ρ hf ht ha (by linarith) ?_ hloc hosc
  simp only [hs, sub_self, abs_zero, mul_zero, expect_const_zero]
  linarith

/-- One-sided bounds on local excess give a two-sided correlation estimate
when the total masses agree. A defective marginal costs twice its weighted
error, once for the mass identity and once for the correlation. -/
theorem projectIntervalBound (f I t : ZMod p → ℝ)
    (a : ι → ZMod p → ℝ) (b : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ f x) (hI : ∀ x, 0 ≤ I x ∧ I x ≤ 1) (ht : ∀ x, |t x| ≤ 1)
    (ha : ∀ i x, 0 ≤ a i x) (hmass : (𝔼 x, f x) = 𝔼 x, I x)
    (hloc : ∀ i, corr (f - I) (a i) ≤ δ * (𝔼 x, a i x)) :
    |corr (f - I) t| ≤ 2 * δ * (∑ i, 𝔼 x, a i x) +
      2 * (𝔼 x, (1 + f x) * |1 - ∑ i, a i x|) +
      ∑ i, 𝔼 x, a i x * (1 + f x) * |t x - b i| := by
  let v := f - I
  let E (x) := (1 + f x) * |1 - ∑ i, a i x|
  have hv (x) : |v x| ≤ 1 + f x := by
    change |f x - I x| ≤ _
    exact abs_le.mpr ⟨by linarith [hf x, (hI x).2], by linarith [(hI x).1]⟩
  have he (x) : |v x - ∑ i, a i x * v x| ≤ E x := by
    rw [← sum_mul, ← one_sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv x) (abs_nonneg _)
  have heq : (𝔼 x, (v x - ∑ i, a i x * v x)) = -(∑ i, corr v (a i)) := by
    rw [expect_sub_distrib, expect_sum_comm]
    have hz : (𝔼 x, v x) = 0 := by
      simp only [v, Pi.sub_apply, expect_sub_distrib, hmass, sub_self]
    rw [hz, zero_sub]
    congr 1
    apply sum_congr rfl
    intro i _
    apply expect_congr rfl
    intro x _
    exact mul_comm _ _
  have hsum : -(∑ i, corr v (a i)) ≤ 𝔼 x, E x := by
    rw [← heq]
    exact expect_le_expect (fun x _ => (le_abs_self _).trans (he x))
  have happ (i : ι) :
      |corr v (a i)| ≤ 2 * δ * (𝔼 x, a i x) - corr v (a i) := by
    have hu : corr v (a i) ≤ δ * (𝔼 x, a i x) := hloc i
    have hn : 0 ≤ δ * (𝔼 x, a i x) := mul_nonneg hδ (expect_nonneg fun x _ => ha i x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : (∑ i, |corr v (a i)|) ≤ 2 * δ * (∑ i, 𝔼 x, a i x) + (𝔼 x, E x) := by
    refine (sum_le_sum (fun i _ => happ i)).trans ?_
    rw [sum_sub_distrib, ← mul_sum, sub_eq_add_neg]
    exact add_le_add le_rfl hsum
  have H := testDecomposition v (fun x => 1 + f x) t E a (fun _ => v) b ht ha
    (fun _ => hv) he
  change |corr v t| ≤ 2 * δ * (∑ i, 𝔼 x, a i x) + 2 * (𝔼 x, E x) +
      ∑ i, 𝔼 x, a i x * (1 + f x) * |t x - b i|
  linarith

/-- With an exact point marginal, local excess at most ρ/4 and weighted
oscillation at most ρ/2 suffice for the desired correlation bound. -/
theorem projectInterval (f I t : ZMod p → ℝ)
    (a : ι → ZMod p → ℝ) (b : ι → ℝ) (ρ : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hI : ∀ x, 0 ≤ I x ∧ I x ≤ 1) (ht : ∀ x, |t x| ≤ 1)
    (ha : ∀ i x, 0 ≤ a i x) (hs : ∀ x, ∑ i, a i x = 1) (hρ : 0 < ρ)
    (hmass : (𝔼 x, f x) = 𝔼 x, I x)
    (hloc : ∀ i, corr (f - I) (a i) ≤ ρ/4 * (𝔼 x, a i x))
    (hosc : (∑ i, 𝔼 x, a i x * (1 + f x) * |t x - b i|) ≤ ρ/2) :
    |corr (f - I) t| ≤ ρ := by
  have H := projectIntervalBound f I t a b (ρ/4) (by linarith) hf hI ht ha hmass hloc
  have hunit : (∑ i, 𝔼 x, a i x) = 1 := by
    rw [← expect_sum_comm]
    simp only [hs, Fintype.expect_const]
  simp only [hunit, hs, sub_self, abs_zero, mul_zero, expect_const_zero] at H
  linarith

end
end Green9
