import Green9.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A finite dense model from simultaneous local models

Starting from zero, a test with large discrepancy prescribes an update
followed by projection to the interval [-B,B]. Each update decreases
mean square distance to every bounded function that meets the tighter
discrepancy requirement on all tests chosen so far.
-/

namespace Green9
open scoped BigOperators
open Finset
noncomputable section

/-- Uniform real correlation on the cyclic group. -/
def corr {p : ℕ} [NeZero p] (f t : ZMod p → ℝ) : ℝ := 𝔼 x, f x * t x

private def clip (B y : ℝ) : ℝ := max (-B) (min B y)

private lemma clip_bound {B : ℝ} (hB : 0 ≤ B) (y : ℝ) : |clip B y| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clip_distance (B y z : ℝ) (hz : |z| ≤ B) :
    (clip B y - z)^2 ≤ (y - z)^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  unfold clip
  rcases le_total y (-B) with hy | hy
  · rw [min_eq_right (hy.trans (hl.trans hu)), max_eq_left hy, ← neg_sq (y - z)]
    exact sq_le_sq' (by linarith) (by linarith)
  rcases le_total y B with hy' | hy'
  · rw [min_eq_right hy', max_eq_right hy]
  · rw [min_eq_left hy', max_eq_right (hl.trans hu)]
    exact sq_le_sq' (by linarith) (by linarith)

variable {p : ℕ} [NeZero p]

private def energy (z g : ZMod p → ℝ) : ℝ := 𝔼 x, (z x - g x)^2

private def update (B ρ : ℝ) (z u : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  clip B (z x + ρ * u x)

private lemma corr_neg_right (f t : ZMod p → ℝ) : corr f (-t) = -corr f t := by
  simp only [corr, Pi.neg_apply, mul_neg, expect_neg_distrib]

/-- Orient the chosen test so that a positive step reduces the discrepancy.
The local comparison still uses the original, unsigned test. -/
private lemma orient_test {f z t : ZMod p → ℝ} {ρ : ℝ}
    (ht : ∀ x, |t x| ≤ 1) (hbad : 2 * ρ < |corr (f - z) t|) :
    ∃ u : ZMod p → ℝ, (∀ x, |u x| ≤ 1) ∧ 2 * ρ < corr (f - z) u ∧
      ∀ g : ZMod p → ℝ, |corr (f - g) t| ≤ ρ → corr (f - g) u ≤ ρ := by
  rcases le_total 0 (corr (f - z) t) with h | h
  · rw [abs_of_nonneg h] at hbad
    exact ⟨t, ht, hbad, fun g hg => (abs_le.mp hg).2⟩
  · rw [abs_of_nonpos h] at hbad
    refine ⟨-t, ?_, ?_, ?_⟩
    · intro x
      simpa only [Pi.neg_apply, abs_neg] using ht x
    · rw [corr_neg_right]
      exact hbad
    · intro g hg
      rw [corr_neg_right]
      linarith [(abs_le.mp hg).1]

private lemma energy_step {f z u g : ZMod p → ℝ} {B ρ : ℝ}
    (hρ : 0 < ρ) (hu : ∀ x, |u x| ≤ 1)
    (hbad : 2 * ρ < corr (f - z) u)
    (hg : ∀ x, |g x| ≤ B) (hgood : corr (f - g) u ≤ ρ) :
    energy (update B ρ z u) g ≤ energy z g - ρ^2 := by
  have hc : corr (z - g) u = corr (f - g) u - corr (f - z) u := by
    unfold corr
    rw [← expect_sub_distrib]
    apply expect_congr rfl
    intro x _
    simp only [Pi.sub_apply]
    ring
  have hcorr : corr (z - g) u ≤ -ρ := by linarith
  have hpt (x : ZMod p) :
      (update B ρ z u x - g x)^2 ≤
        (z x - g x)^2 + (2 * ρ) * ((z - g) x * u x) + ρ^2 := by
    refine (clip_distance B (z x + ρ * u x) (g x) (hg x)).trans ?_
    have hsq : (u x)^2 ≤ 1 := by
      simpa only [one_pow] using sq_le_sq' (abs_le.mp (hu x)).1 (abs_le.mp (hu x)).2
    have huρ := mul_le_mul_of_nonneg_left hsq (sq_nonneg ρ)
    simp only [Pi.sub_apply]
    nlinarith
  calc
    energy (update B ρ z u) g ≤
        𝔼 x, ((z x - g x)^2 + (2 * ρ) * ((z - g) x * u x) + ρ^2) :=
      expect_le_expect (fun x _ => hpt x)
    _ = energy z g + (2 * ρ) * corr (z - g) u + ρ^2 := by
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect]
      rfl
    _ ≤ energy z g - ρ^2 := by nlinarith

/-- Under failure of a global model, build a finite list of tests and an
iterate with an energy bound against every common local comparator. -/
private lemma adversarial_list
    (f : ZMod p → ℝ) (T : Set (ZMod p → ℝ)) (B ρ : ℝ)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (ht : ∀ t ∈ T, ∀ x, |t x| ≤ 1)
    (hbad : ∀ z : ZMod p → ℝ, (∀ x, |z x| ≤ B) →
      ∃ t ∈ T, 2 * ρ < |corr (f - z) t|) (n : ℕ) :
    ∃ ts : Fin n → ZMod p → ℝ, ∃ z : ZMod p → ℝ,
      (∀ i, ts i ∈ T) ∧ (∀ x, |z x| ≤ B) ∧
        ∀ g : ZMod p → ℝ, (∀ x, |g x| ≤ B) → (∀ i, |corr (f - g) (ts i)| ≤ ρ) →
          energy z g ≤ B^2 - (n : ℝ) * ρ^2 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, 0, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro x
      simpa only [Pi.zero_apply, abs_zero] using hB
    · intro g hg _
      simp only [Nat.cast_zero, zero_mul, sub_zero, energy, Pi.zero_apply, zero_sub, neg_sq]
      apply expect_le univ_nonempty
      intro x _
      exact sq_le_sq' (abs_le.mp (hg x)).1 (abs_le.mp (hg x)).2
  | succ n ih =>
    obtain ⟨ts, z, hts, hz, he⟩ := ih
    obtain ⟨t, hT, hdisc⟩ := hbad z hz
    obtain ⟨u, hu, hgu, hcomp⟩ := orient_test (ht t hT) hdisc
    refine ⟨Fin.cons t ts, update B ρ z u, ?_, fun _ => clip_bound hB _, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hT
      · simpa only [Fin.cons_succ] using hts j
    · intro g hg hall
      have hfirst : |corr (f - g) t| ≤ ρ := by
        simpa only [Fin.cons_zero] using hall 0
      have htail (i : Fin n) : |corr (f - g) (ts i)| ≤ ρ := by
        simpa only [Fin.cons_succ] using hall i.succ
      refine (energy_step hρ hu hgu hg (hcomp g hfirst)).trans ?_
      rw [Nat.cast_succ]
      linarith [he g hg htail]

/-- A model against every list of m tests implies a model against all
tests simultaneously, with twice the allowed correlation error. -/
theorem dense_model {p : ℕ} [NeZero p] (f : ZMod p → ℝ)
    (T : Set (ZMod p → ℝ)) (B ρ : ℝ) (m : ℕ)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hm : B^2 < (m : ℝ) * ρ^2)
    (ht : ∀ t ∈ T, ∀ x, |t x| ≤ 1)
    (hloc : ∀ ts : Fin m → ZMod p → ℝ, (∀ i, ts i ∈ T) →
      ∃ g : ZMod p → ℝ, (∀ x, |g x| ≤ B) ∧ ∀ i, |corr (f - g) (ts i)| ≤ ρ) :
    ∃ g : ZMod p → ℝ, (∀ x, |g x| ≤ B) ∧ ∀ t ∈ T, |corr (f - g) t| ≤ 2 * ρ := by
  by_contra! hbad
  obtain ⟨ts, z, hts, _, he⟩ := adversarial_list f T B ρ hB hρ ht hbad m
  obtain ⟨g, hg, hcomp⟩ := hloc ts hts
  have enonneg : 0 ≤ energy z g := expect_nonneg (fun _ _ => sq_nonneg _)
  exact (not_lt_of_ge (enonneg.trans (he g hg hcomp))) (sub_neg.mpr hm)

end
end Green9
