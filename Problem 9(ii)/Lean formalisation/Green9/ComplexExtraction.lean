import Green9.Extraction
import Green9.TruncateSlice

/-!
# Extracting a graph piece from a complex slice

The phases from one alignment enter the Gram matrix with complex
conjugation on the second vector. This gives a common difference
spectrum of the translated input, allowing the same graph extraction
as for real inputs.
-/
namespace Green9
namespace CGram
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

variable {p : ℕ} [NeZero p]

private lemma mean_energy (F : ZMod p → ℂ) (W : ZMod p → ℂ)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖𝔼 x, F x * W x‖^2 ≤ ‖𝔼 x, W x * conj (W x)‖ := by
  have hmean : ‖𝔼 x, F x * W x‖ ≤ 𝔼 x, ‖W x‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
    intro x _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hF x)
  calc
    _ ≤ (𝔼 x, ‖W x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hmean _
    _ ≤ 𝔼 x, ‖W x‖^2 := by
      simpa only [one_mul, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1 : ℝ)) (fun x => ‖W x‖)
    _ = _ := by
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)]

/-- Align all correlations before applying Cauchy--Schwarz. -/
private lemma gram_lower {ι : Type} (E : Finset ι) (V : ι → ZMod p → ℂ)
    (F : ZMod p → ℂ) (η : ℝ) (hη : 0 < η) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hE : ∀ z ∈ E, η ≤ ‖𝔼 x, F x * V z x‖) :
    η^2 * (E.card : ℝ)^2 ≤
      ∑ z ∈ E ×ˢ E, ‖𝔼 x, V z.1 x * conj (V z.2 x)‖ := by
  let c (z : ι) : ℂ := 𝔼 x, F x * V z x
  let ψ (z : ι) : ℂ := (‖c z‖ : ℂ) / c z
  let W (x : ZMod p) := ∑ z ∈ E, ψ z * V z x
  have hpos (z) (hz : z ∈ E) : 0 < ‖c z‖ := hη.trans_le (hE z hz)
  have hψ (z) (hz : z ∈ E) : ‖ψ z‖ = 1 := by
    rw [show ψ z = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (hpos z hz).ne']
  have hsum : (𝔼 x, F x * W x) = ((∑ z ∈ E, ‖c z‖ : ℝ) : ℂ) := by
    simp only [W, mul_sum, expect_sum_comm, Complex.ofReal_sum]
    apply sum_congr rfl
    intro z hz
    calc
      _ = ψ z * c z := by
        unfold c
        rw [mul_expect]
        apply expect_congr rfl
        intro x _
        ring
      _ = _ := div_mul_cancel₀ _ (norm_pos_iff.mp (hpos z hz))
  have hl : η * (E.card : ℝ) ≤ ‖𝔼 x, F x * W x‖ := by
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun z hz => hE z hz)
  have hexpand : (𝔼 x, W x * conj (W x)) =
      ∑ z ∈ E ×ˢ E, (ψ z.1 * conj (ψ z.2)) * (𝔼 x, V z.1 x * conj (V z.2 x)) := by
    simp only [W, map_sum, map_mul, sum_mul_sum, expect_sum_comm, sum_product]
    refine sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
    rw [mul_expect]
    apply expect_congr rfl
    intro x _
    ring
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hl 2).trans ((mean_energy F W hF).trans ?_)
  rw [hexpand]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro z hz
  obtain ⟨h₁, h₂⟩ := mem_product.mp hz
  rw [norm_mul, norm_mul, Complex.norm_conj, hψ _ h₁, hψ _ h₂, one_mul, one_mul]

private def translateVector (B : ZMod p → ℂ) (z : ZMod p × ZMod p) (x : ZMod p) : ℂ :=
  B (x + z.1) * ZMod.stdAddChar (-(x * z.2))

private lemma translate_pairing (F B : ZMod p → ℂ) (z : ZMod p × ZMod p) :
    (𝔼 x, F x * translateVector B z x) =
      cCoeff (fun x => F x * B (x + z.1)) z.2 := by
  simp only [translateVector, cCoeff, mul_assoc]

/-- The Fourier magnitude associated to a difference of two indices. -/
def shiftCoeff (B : ZMod p → ℂ) (z : ZMod p × ZMod p) : ℝ :=
  ‖cCoeff (fun x => conj (B x) * B (x + z.1)) z.2‖

private lemma translate_gram (B : ZMod p → ℂ) (z w : ZMod p × ZMod p) :
    ‖𝔼 x, translateVector B z x * conj (translateVector B w x)‖ =
      shiftCoeff B (z - w) := by
  have he : (𝔼 x, translateVector B z x * conj (translateVector B w x)) =
      ZMod.stdAddChar (w.1 * (z.2 - w.2)) *
        cCoeff (fun x => conj (B x) * B (x + (z.1 - w.1))) (z.2 - w.2) := by
    unfold cCoeff
    rw [mul_expect]
    apply Fintype.expect_equiv (Equiv.addRight w.1)
    intro x
    change translateVector B z x * conj (translateVector B w x) =
      ZMod.stdAddChar (w.1 * (z.2 - w.2)) *
        ((conj (B (x + w.1)) * B (x + w.1 + (z.1 - w.1))) *
          ZMod.stdAddChar (-((x + w.1) * (z.2 - w.2))))
    rw [show x + w.1 + (z.1 - w.1) = x + z.1 by abel]
    unfold translateVector
    rw [map_mul, ← AddChar.map_neg_eq_conj,
      neg_neg]
    have hchar :
        ZMod.stdAddChar (-(x * z.2)) * ZMod.stdAddChar (x * w.2) =
          ZMod.stdAddChar (w.1 * (z.2 - w.2)) *
            ZMod.stdAddChar (-((x + w.1) * (z.2 - w.2))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination B (x + z.1) * conj (B (x + w.1)) * hchar
  rw [he, norm_mul, norm_char, one_mul]
  rfl

private lemma shiftCoeff_mass (B : ZMod p → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) (h : ZMod p) :
    ∑ r : ZMod p, shiftCoeff B (h, r)^2 ≤ 1 := by
  apply slice_mass (f := fun x => conj (B x) * B (x + h))
  intro x
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (hB x) (norm_nonneg _) (hB _)

private lemma shiftCoeff_bound (B : ZMod p → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1)
    (z : ZMod p × ZMod p) : shiftCoeff B z ≤ 1 := by
  have hs : shiftCoeff B z ^ 2 ≤ 1 :=
    (single_le_sum (f := fun r => shiftCoeff B (z.1, r)^2) (fun _ _ => sq_nonneg _)
      (mem_univ z.2)).trans (shiftCoeff_mass B hB z.1)
  nlinarith

/-- The same difference set works for all first inputs and all selections
of indices at the specified threshold. -/
def shiftSpectrum (B : ZMod p → ℂ) (η : ℝ) : Finset (ZMod p × ZMod p) :=
  univ.filter (fun z => η^2 / 2 ≤ shiftCoeff B z)

theorem shiftSpectrum_card (B : ZMod p → ℂ) (η : ℝ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    (shiftSpectrum B η).card * η^4 ≤ 4 * (p : ℝ) := by
  have htotal : ∑ z : ZMod p × ZMod p, shiftCoeff B z ^ 2 ≤ (p : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum (s := univ) (fun h _ => shiftCoeff_mass B hB h)).trans_eq ?_
    simp [ZMod.card]
  have h : (shiftSpectrum B η).card * (η^2 / 2)^2 ≤ (p : ℝ) := by
    calc
      _ = ∑ _z ∈ shiftSpectrum B η, (η^2 / 2)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ shiftSpectrum B η, shiftCoeff B z ^ 2 := by
        apply sum_le_sum
        intro z hz
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hz).2 _
      _ ≤ ∑ z : ZMod p × ZMod p, shiftCoeff B z ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := htotal
  linarith only [h]

/-- At least a fraction η²/2 of the ordered pairs in E have difference
in the fixed shift spectrum of B. The cardinality bound for this
spectrum is independent of the number of frequencies above any shift. -/
theorem correlation_pairs (F B : ZMod p → ℂ) (η : ℝ) (E : Finset (ZMod p × ZMod p))
    (hη : 0 < η) (hF : ∀ x, ‖F x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hE : ∀ z ∈ E, η ≤ ‖cCoeff (fun x => F x * B (x + z.1)) z.2‖) :
    η^2 / 2 * (E.card : ℝ)^2 ≤
      (((E ×ˢ E).filter fun z => z.1 - z.2 ∈ shiftSpectrum B η).card : ℝ) := by
  have hlow := gram_lower E (translateVector B) F η hη hF (fun z hz => by
    rw [translate_pairing]
    exact hE z hz)
  simp only [translate_gram] at hlow
  have hu : ∑ z ∈ E ×ˢ E, shiftCoeff B (z.1 - z.2) ≤
      (E.card : ℝ)^2 * (η^2 / 2) +
      (((E ×ˢ E).filter fun z => z.1 - z.2 ∈ shiftSpectrum B η).card : ℝ) := by
    calc
      _ ≤ ∑ z ∈ E ×ˢ E, (η^2 / 2 + if z.1 - z.2 ∈ shiftSpectrum B η then 1 else 0) := by
        refine sum_le_sum fun z _ => ?_
        split
        · exact (shiftCoeff_bound B hB _).trans (le_add_of_nonneg_left (by positivity))
        · rename_i h
          have hlt : shiftCoeff B (z.1 - z.2) < η^2 / 2 := by
            by_contra! hle
            exact h (mem_filter.mpr ⟨mem_univ _, hle⟩)
          rw [add_zero]
          exact hlt.le
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul,
          sum_boole, sq (E.card : ℝ)]
  linarith only [hlow, hu]

/-- Combined form with the small set exhibited existentially. -/
theorem many_differences_in_small_set (F B : ZMod p → ℂ) (η : ℝ)
    (E : Finset (ZMod p × ZMod p)) (hη : 0 < η)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hE : ∀ z ∈ E, η ≤ ‖cCoeff (fun x => F x * B (x + z.1)) z.2‖) :
    ∃ S : Finset (ZMod p × ZMod p), (S.card : ℝ) * η^4 ≤ 4 * (p : ℝ) ∧
      η^2 / 2 * (E.card : ℝ)^2 ≤ (((E ×ˢ E).filter fun z => z.1 - z.2 ∈ S).card : ℝ) :=
  ⟨shiftSpectrum B η, shiftSpectrum_card B η hB, correlation_pairs F B η E hη hF hB hE⟩

end
end CGram

open Finset
open scoped Pointwise

/-- Hereditary extraction for arbitrary complex factors with norm at most one. -/
theorem complex_slice {p : ℕ} [NeZero p] (F B : ZMod p → ℂ) {η : ℝ}
    (T : Finset (ZMod p × ZMod p)) (hη : 0 < η) (hη1 : η ≤ 1)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hT : ∀ z ∈ T, η ≤ ‖cCoeff (fun x => F x * B (x + z.1)) z.2‖) :
    StructuredSlice η T := by
  intro E he hne
  obtain ⟨S,hS,hedge⟩  := CGram.many_differences_in_small_set F B η E hη hF hB
    (fun z hz => hT z (he hz))
  obtain ⟨X,hx,hs,hb⟩ := extract_differences E S (η^2 / 2) (by positivity)
    (by nlinarith) hne hedge
  refine ⟨X,hx,by linarith,?_,?_⟩
  · have hh := pow_le_pow_left₀ (by positivity) hS 4
    calc
      _ = 512 * η^16 * (((X-X).card : ℝ) * ((η^2 / 2)^9 * (E.card : ℝ)^3)) := by ring
      _ ≤ 512 * η^16 * (4000000 * (S.card : ℝ)^4) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (512 * 4000000) * ((S.card : ℝ) * η^4)^4 := by ring
      _ ≤ (512 * 4000000) * (4 * (p : ℝ))^4 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [sq]
    exact ruzsa_triangle_inequality_add_sub_sub X X X

end Green9
