import Green9.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Five-term progression counting by iterated Cauchy–Schwarz

The sums in this file are normalized using uniform averages. The functions
are real, so taking a multiplicative derivative requires no conjugation.
-/

namespace Green9
open scoped BigOperators
open Finset
noncomputable section

/-- The order-`n` cube average, equal to the Gowers norm to power `2^n`
for positive `n`. The order-zero value is the signed mean. -/
def cube (p : ℕ) [NeZero p] : ℕ → (ZMod p → ℝ) → ℝ
  | 0, f => 𝔼 x, f x
  | n+1, f => 𝔼 h, cube p n (fun x => f x * f (x + h))

section Averaging
variable {X G : Type} [Fintype X] [Fintype G] [AddCommGroup X] [AddCommGroup G]

private lemma shiftMean (b : X → ℝ) (u : X) :
    (𝔼 x, b (x + u)) = 𝔼 x, b x :=
  Fintype.expect_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

private lemma powerMean (f : X → ℝ) (n : ℕ) :
    (𝔼 x, f x) ^ (2 ^ n) ≤ 𝔼 x, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
      simpa only [one_mul, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) f
    simp only [pow_succ' (2 : ℕ), pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => f x ^ 2))

/-- Average in a direction preserving one factor, then remove it by
Cauchy–Schwarz. The remaining correlation is averaged over one new shift. -/
private lemma removeFactor (a b : X → ℝ) (d : G → X) (B : ℝ)
    (hd : ∀ t h, d (t + h) = d t + d h)
    (ha : ∀ x h, a (x + d h) = a x) (hb : ∀ x, |a x| ≤ B) :
    (𝔼 x, a x * b x) ^ 2 ≤ B ^ 2 * 𝔼 h, 𝔼 x, b x * b (x + d h) := by
  let m (x : X) := 𝔼 h, b (x + d h)
  have he : (𝔼 x, a x * m x) = 𝔼 x, a x * b x := by
    simp only [m, mul_expect]
    rw [expect_comm]
    apply Eq.trans _ (Fintype.expect_const (ι := G) (𝔼 x, a x * b x))
    apply expect_congr rfl
    intro h _
    simpa only [ha] using shiftMean (fun x => a x * b x) (d h)
  have hm : (𝔼 x, m x ^ 2) = 𝔼 h, 𝔼 x, b x * b (x + d h) := by
    calc
      _ = 𝔼 x, 𝔼 t, 𝔼 h, b (x + d t) * b (x + d (t + h)) := by
        simp only [m, sq, Fintype.expect_mul_expect]
        apply expect_congr rfl
        intro x _
        apply expect_congr rfl
        intro t _
        exact (Fintype.expect_equiv (Equiv.addLeft t) _ _ (fun _ => rfl)).symm
      _ = 𝔼 _t : G, 𝔼 h, 𝔼 x, b x * b (x + d h) := by
        rw [expect_comm]
        apply expect_congr rfl
        intro t _
        rw [expect_comm]
        apply expect_congr rfl
        intro h _
        simp only [hd, ← add_assoc]
        exact shiftMean (fun x => b x * b (x + d h)) (d t)
      _ = _ := Fintype.expect_const _
  have hab : (𝔼 x, a x ^ 2) ≤ B ^ 2 := by
    apply expect_le univ_nonempty
    intro x _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
  rw [← he, ← hm]
  exact (expect_mul_sq_le_sq_mul_sq univ a m).trans
    (mul_le_mul_of_nonneg_right hab (expect_nonneg fun _ _ => sq_nonneg _))

end Averaging

section Directions
variable {p : ℕ} [NeZero p] {X ι : Type} [Fintype X] [AddCommGroup X] [DecidableEq ι]

/-- A general von Neumann bound. Each auxiliary factor has a direction of
translation under which it is invariant and the target moves by the shift.
No algebraic independence between the directions is required. -/
theorem directional_bound (φ : X → ZMod p)
    (hu : ∀ f : ZMod p → ℝ, (𝔼 x, f (φ x)) = 𝔼 y, f y)
    (s : Finset ι) (f : ZMod p → ℝ) (F : ι → X → ℝ) (B : ℝ)
    (hb : ∀ i ∈ s, ∀ x, |F i x| ≤ B)
    (hd : ∀ i ∈ s, ∃ d : ZMod p → X,
      (∀ a b, d (a + b) = d a + d b) ∧ (∀ x h, φ (x + d h) = φ x + h) ∧
        ∀ x h, F i (x + d h) = F i x) :
    (𝔼 x, f (φ x) * ∏ i ∈ s, F i x) ^ (2 ^ s.card) ≤
      (B ^ s.card) ^ (2 ^ s.card) * cube p s.card f := by
  induction s using Finset.induction_on generalizing f F B with
  | empty => simp [cube, hu f]
  | @insert i s hi ih =>
    obtain ⟨d, hadd, hφ, hfix⟩ := hd i (mem_insert_self _ _)
    let b (x : X) := f (φ x) * ∏ j ∈ s, F j x
    let H (h : ZMod p) := 𝔼 x, b x * b (x + d h)
    have hstep : (𝔼 x, F i x * b x) ^ 2 ≤ B ^ 2 * 𝔼 h, H h :=
      removeFactor (F i) b d B hadd hfix (hb i (mem_insert_self _ _))
    have hind (h : ZMod p) :
        H h ^ (2 ^ s.card) ≤
          ((B ^ 2) ^ s.card) ^ (2 ^ s.card) * cube p s.card (fun x => f x * f (x + h)) := by
      let F' (j : ι) (x : X) := F j x * F j (x + d h)
      have hF (j : ι) (hj : j ∈ s) (x : X) : |F' j x| ≤ B ^ 2 := by
        have h₁ := hb j (mem_insert_of_mem hj)
        unfold F'
        rw [abs_mul, sq]
        exact mul_le_mul (h₁ x) (h₁ _) (abs_nonneg _) ((abs_nonneg _).trans (h₁ x))
      have hDir (j : ι) (hj : j ∈ s) : ∃ t : ZMod p → X,
          (∀ a b, t (a + b) = t a + t b) ∧ (∀ x a, φ (x + t a) = φ x + a) ∧
          ∀ x a, F' j (x + t a) = F' j x := by
        obtain ⟨t, ht, htφ, htfix⟩ := hd j (mem_insert_of_mem hj)
        refine ⟨t, ht, htφ, ?_⟩
        intro x a
        simp only [F', add_right_comm x (t a) (d h), htfix]
      have hEq : H h = 𝔼 x, (f (φ x) * f (φ x + h)) * ∏ j ∈ s, F' j x := by
        apply expect_congr rfl
        intro x _
        simp only [b, F', hφ, prod_mul_distrib]
        ring
      rw [hEq]
      exact ih (fun x => f x * f (x + h)) F' (B ^ 2) hF hDir
    have hl : (𝔼 x, f (φ x) * ∏ j ∈ insert i s, F j x) = 𝔼 x, F i x * b x := by
      apply expect_congr rfl
      intro x _
      simp only [b, prod_insert hi]
      ring
    rw [hl, card_insert_of_not_mem hi, pow_succ' (2 : ℕ), pow_mul]
    calc
      _ ≤ (B ^ 2 * 𝔼 h, H h) ^ (2 ^ s.card) :=
        pow_le_pow_left₀ (sq_nonneg _) hstep _
      _ ≤ (B ^ 2) ^ (2 ^ s.card) * 𝔼 h, H h ^ (2 ^ s.card) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (powerMean H _) (pow_nonneg (sq_nonneg _) _)
      _ ≤ (B ^ 2) ^ (2 ^ s.card) *
          𝔼 h, ((B ^ 2) ^ s.card) ^ (2 ^ s.card) *
            cube p s.card (fun x => f x * f (x + h)) :=
        mul_le_mul_of_nonneg_left (expect_le_expect (fun h _ => hind h))
          (pow_nonneg (sq_nonneg _) _)
      _ = _ := by
        rw [← mul_expect, ← mul_assoc, ← mul_pow, ← pow_succ', cube, pow_mul]
        have hpow : (B ^ 2) ^ (s.card + 1) = (B ^ (s.card+1)) ^ 2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [hpow]

end Directions

section FiveTerms
variable {p : ℕ} [Fact p.Prime]

/-- The five linear forms evaluated at (base, difference). -/
def apForm (i : Fin 5) (z : ZMod p × ZMod p) : ZMod p :=
  z.1 + (i.val : ZMod p) * z.2

private lemma formMean (i : Fin 5) (f : ZMod p → ℝ) :
    (𝔼 z : ZMod p × ZMod p, f (apForm i z)) = 𝔼 y, f y := by
  rw [← univ_product_univ, expect_product, expect_comm]
  apply Eq.trans _ (Fintype.expect_const (ι := ZMod p) (𝔼 x, f x))
  apply expect_congr rfl
  intro d _
  exact shiftMean f ((i.val : ZMod p) * d)

/-- Five-term generalized von Neumann inequality with any distinguished slot.
The functions in the other slots need only obey a pointwise bound. -/
theorem generalized_von_neumann (hp : 8 < p) (i : Fin 5)
    (v : ZMod p → ℝ) (F : Fin 5 → ZMod p → ℝ) (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hf : ∀ j, ∀ x, |F j x| ≤ B)
    (hu : cube p 4 v ≤ ε ^ 16) :
    |𝔼 z : ZMod p × ZMod p, v (apForm i z) *
      ∏ j ∈ univ.erase i, F j (apForm j z)| ≤ B ^ 4 * ε := by
  let G (j : Fin 5) (z : ZMod p × ZMod p) := F j (apForm j z)
  have hdir (j : Fin 5) (hj : j ∈ univ.erase i) :
      ∃ d : ZMod p → ZMod p × ZMod p,
        (∀ a b, d (a + b) = d a + d b) ∧ (∀ x h, apForm i (x + d h) = apForm i x + h) ∧
        ∀ x h, G j (x + d h) = G j x := by
    have hne : (i.val : ZMod p) - (j.val : ZMod p) ≠ 0 := by
      intro heq
      have hh := congrArg ZMod.val (sub_eq_zero.mp heq)
      rw [ZMod.val_natCast_of_lt (by omega : i.val < p),
          ZMod.val_natCast_of_lt (by omega : j.val < p)] at hh
      exact (mem_erase.mp hj).1 (Fin.ext hh.symm)
    let c := ((i.val : ZMod p) - (j.val : ZMod p))⁻¹
    refine ⟨fun h => (-(j.val : ZMod p) * (c*h), c*h), ?_, ?_, ?_⟩
    · intro a b
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    · intro z h
      simp only [apForm, Prod.fst_add, Prod.snd_add]
      have hc : ((i.val : ZMod p) - (j.val : ZMod p)) * c = 1 := mul_inv_cancel₀ hne
      linear_combination h * hc
    · intro z h
      unfold G
      congr 1
      simp only [apForm, Prod.fst_add, Prod.snd_add]
      ring
  have hc : (univ.erase i).card = 4 := by simp
  have main := directional_bound (apForm i) (formMean i) (univ.erase i) v G B
    (fun j _ z => hf j (apForm j z)) hdir
  rw [hc, show (2 : ℕ)^4 = 16 from rfl] at main
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (pow_nonneg hB _) hε)
    (by decide : (16 : ℕ) ≠ 0)).mp
  rw [← abs_pow, abs_of_nonneg (by positivity), mul_pow]
  exact main.trans (mul_le_mul_of_nonneg_left hu (by positivity))

private def apMix (F : Fin 5 → ZMod p → ℝ) : ℝ :=
  𝔼 z : ZMod p × ZMod p, ∏ i : Fin 5, F i (apForm i z)

private lemma apMix_const (f : ZMod p → ℝ) :
    apMix (fun _ => f) = normalizedCount p f := by
  rw [apMix, Fintype.expect_eq_sum_div_card, Fintype.card_prod, ZMod.card,
    Nat.cast_mul, normalizedCount, sq, count, Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro d _
  norm_num [Fin.prod_univ_succ, apForm]
  ring

/-- Transfer a five-term count from one bounded function to another.
Telescoping changes one slot at a time, so the loss is exactly five times
the single-slot bound. -/
theorem transfer (hp : 8 < p) (f g : ZMod p → ℝ) (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (hu : cube p 4 (f - g) ≤ ε ^ 16) :
    |normalizedCount p f - normalizedCount p g| ≤ 5 * B ^ 4 * ε := by
  let F (s : Finset (Fin 5)) (j : Fin 5) : ZMod p → ℝ := if j ∈ s then f else g
  have hstep (i : Fin 5) (s : Finset (Fin 5)) (hi : i ∉ s) :
      |apMix (F (insert i s)) - apMix (F s)| ≤ B ^ 4 * ε := by
    have hbound (j : Fin 5) (x : ZMod p) : |F s j x| ≤ B := by
      unfold F
      split
      · exact hf x
      · exact hg x
    have h : apMix (F (insert i s)) - apMix (F s) =
        𝔼 z : ZMod p × ZMod p, (f - g) (apForm i z) *
          ∏ j ∈ univ.erase i, F s j (apForm j z) := by
      unfold apMix
      rw [← expect_sub_distrib]
      apply expect_congr rfl
      intro z _
      have hprod :
          (∏ j ∈ univ.erase i, F (insert i s) j (apForm j z)) =
          ∏ j ∈ univ.erase i, F s j (apForm j z) := by
        apply prod_congr rfl
        intro j hj
        simp [F, (mem_erase.mp hj).1]
      rw [← mul_prod_erase _ (fun j => F (insert i s) j (apForm j z)) (mem_univ i),
          ← mul_prod_erase _ (fun j => F s j (apForm j z)) (mem_univ i), hprod,
          ← sub_mul, Pi.sub_apply]
      simp only [F, mem_insert_self, if_true, hi, if_false]
    rw [h]
    exact generalized_von_neumann hp i (f - g) (F s) B ε hB hε hbound hu
  have ht (s : Finset (Fin 5)) :
      |apMix (F s) - apMix (F ∅)| ≤ (s.card : ℝ) * (B ^ 4 * ε) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      calc
        _ ≤ |apMix (F (insert i s)) - apMix (F s)| + |apMix (F s) - apMix (F ∅)| :=
          abs_sub_le _ _ _
        _ ≤ B ^ 4 * ε + (s.card : ℝ) * (B ^ 4 * ε) := add_le_add (hstep i s hi) ih
        _ = _ := by
          rw [card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one]
          ring
  have hend := ht univ
  simp only [F, mem_univ, if_true, not_mem_empty, if_false, apMix_const, card_univ,
    Fintype.card_fin] at hend
  simpa only [Nat.cast_ofNat, mul_assoc] using hend

end FiveTerms
end
end Green9
