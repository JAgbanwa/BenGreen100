import Green9.Cells
import Green9.Chain
import Green9.Projection
import Green9.Scales

/-!
# The remaining analytic statement, formulated independently of AP-freeness

The predicates below describe estimates at a finite scale J. There is no
axiom declaring that they hold. Only the implications are proved here.
-/
namespace Green9
noncomputable section
open scoped BigOperators
open Finset

/-- The two size controls needed on the weight. The tests and the local
growth estimate make sense for an arbitrary nonnegative function. -/
def Controlled {p : ℕ} [NeZero p] (N : ℕ) (f : ZMod p → ℝ) (c : ℝ) : Prop :=
  (∀ x, 0 ≤ f x ∧ f x ≤ (Real.log (2 * (N : ℝ))) ^ c) ∧
  ∀ D : ℝ, 1 ≤ D → ∀ u, GoodCell N p D u → corr f u ≤ D^c * (𝔼 x, u x)

theorem record_controlled {N p : ℕ} [NeZero p] {c : ℝ} {A : Finset ℕ}
    (hN : 2 ≤ N) (hp : 8 * N < p) (hc : 0 < c)
    (hr : IsRecord c N A) (hw : 1 ≤ weight c N A) :
    Controlled N (rescaled N p A) c :=
  ⟨fun x => ⟨rescaled_nonneg N p A x, rescaled_le (by omega) hr hw x⟩,
    fun _ hD _ hu => hu.local_mean hN hp hc hr hD⟩

/-- The number of tests used by the finite energy descent. -/
def testBudget (J : ℝ) : ℕ := ⌊J^2 / (tol J)^2⌋₊ + 1

theorem testBudget_spec {J : ℝ} (hJ : 0 < J) :
    J^2 < (testBudget J : ℝ) * (tol J)^2 := by
  have h := tol_pos hJ
  apply (div_lt_iff₀ (by positivity)).mp
  unfold testBudget
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- A common set of cells and constants approximating one finite list.
The first error controls the marginal and the second controls oscillation. -/
def ApproxOnCells {p m : ℕ} [NeZero p] (N : ℕ) (f : ZMod p → ℝ)
    (J D : ℝ) (ts : Fin m → ZMod p → ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ZMod p → ℝ) (b : Fin m → Fin n → ℝ),
    (∀ i, GoodCell N p D (a i)) ∧
    (𝔼 x, (J + f x) * |1 - ∑ i, a i x|) ≤ tol J / 16 ∧
    ∀ j, (∑ i, 𝔼 x, a i x * (J + f x) * |ts j x - b j i|) ≤ tol J / 16

def RegularAt {p : ℕ} [NeZero p] (N : ℕ) (f : ZMod p → ℝ) (J D : ℝ) : Prop :=
  ∀ ts : Fin (testBudget J) → ZMod p → ℝ,
    (∀ j, ts j ∈ dualTests p) → ApproxOnCells N f J D ts

/-- Open input of this formalisation. The same d controls the required
ambient size and the logarithmic length ratio in the cells. The hypothesis
only concerns joint approximation of fourth-order dual functions.
It contains neither an AP-free condition nor a bound for r₅. -/
def DualRegularity : Prop :=
  ∃ (K : ℝ) (d : ℕ), 128 ≤ K ∧ 1 ≤ d ∧
  ∀ (N p : ℕ) [Fact p.Prime], 2 ≤ N → 8 * N < p → p ≤ 16 * N →
  ∀ J : ℝ, K ≤ J → J^d ≤ Real.log (2 * (N : ℝ)) →
  ∀ (c : ℝ) (f : ZMod p → ℝ), 0 < c → c * (d : ℝ) ≤ 1 →
    Controlled N f c → RegularAt N f J (J^d)

variable {p N : ℕ} [Fact p.Prime] {A : Finset ℕ} {c J : ℝ} {d : ℕ}

theorem regular_model (hN : 2 ≤ N) (hp : 8 * N < p) (hc : 0 < c)
    (hr : IsRecord c N A) (hJ : 1 ≤ J) (hd : c * (d : ℝ) ≤ 1)
    (hreg : RegularAt N (rescaled N p A) J (J^d)) :
    ∃ g, GoodModel (rescaled N p A) g J := by
  have hj := zero_lt_one.trans_le hJ
  have ht := tol_pos hj
  apply dense_model (rescaled N p A) (dualTests p) J (tol J) (testBudget J)
    hj.le ht (testBudget_spec hj) dualTests_bound
  intro ts hts
  obtain ⟨n,a,b,ha,hm,ho⟩ := hreg ts hts
  refine projectTestsApprox _ ts a b J (tol J) (rescaled_nonneg N p A)
    (fun j => dualTests_bound _ (hts j)) (fun i => (ha i).nonneg)
    hj.le (by linarith) ?_ (fun j => by linarith [ho j])
  intro i
  exact ((ha i).local_mean hN hp hc hr (one_le_pow₀ hJ)).trans
    (mul_le_mul_of_nonneg_right (local_growth hJ hd)
      (expect_nonneg fun x _ => (ha i).nonneg x))

private lemma tol_le_one (hJ : 1 ≤ J) : tol J ≤ 1 := by
  have hj := zero_lt_one.trans_le hJ
  have h₁ : 1 / J^8 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJ) (by positivity)
  have h₂ : (1 / J^8)^16 ≤ 1 := pow_le_one₀ (by positivity) h₁
  have h₃ : 1 ≤ (4*J)^15 := one_le_pow₀ (by linarith)
  unfold tol
  apply div_le_one_of_le₀ _ (by positivity)
  linarith

/-- At the initial scale the interval itself is a good model.
No assumption of small U⁴ discrepancy is needed here. -/
theorem regular_interval (hN : 2 ≤ N) (hp : 8 * N < p) (hc : 0 < c)
    (hr : IsRecord c N A) (hJ : 1 ≤ J) (hsmall : (J^d)^c - 1 ≤ tol J / 16)
    (hreg : RegularAt N (rescaled N p A) J (J^d)) :
    GoodModel (rescaled N p A) (indicator p (Finset.Icc 1 N)) J := by
  constructor
  · intro x
    obtain ⟨hx, hx'⟩ := interval_bounds p N x
    rw [abs_of_nonneg hx]
    exact hx'.trans hJ
  intro t ht
  have hj := zero_lt_one.trans_le hJ
  have htpos := tol_pos hj
  have htone := tol_le_one hJ
  let f := rescaled N p A
  obtain ⟨n,a,b,ha,hm,ho⟩ := hreg (fun _ => t) (fun _ => ht)
  let j : Fin (testBudget J) := ⟨0, Nat.succ_pos _⟩
  have hmass : (∑ i, 𝔼 x, a i x) ≤ 2 := by
    have hu : (𝔼 x, ((∑ i, a i x) - 1)) ≤ 𝔼 x, (J + f x) * |1 - ∑ i, a i x| := by
      apply expect_le_expect
      intro x _
      rw [← neg_sub]
      exact (neg_le_abs _).trans (le_mul_of_one_le_left (abs_nonneg _)
        (hJ.trans (le_add_of_nonneg_right (rescaled_nonneg _ _ _ _))))
    rw [expect_sub_distrib, expect_sum_comm, Fintype.expect_const] at hu
    change (𝔼 x, (J + f x) * |1 - ∑ i, a i x|) ≤ _ at hm
    linarith
  have he : (𝔼 x, (1 + f x) * |1 - ∑ i, a i x|) ≤ tol J / 16 := by
    apply le_trans _ hm
    exact expect_le_expect (fun x _ => mul_le_mul_of_nonneg_right
      (add_le_add_right hJ _) (abs_nonneg _))
  have hos : (∑ i, 𝔼 x, a i x * (1 + f x) * |t x - b j i|) ≤ tol J / 16 := by
    apply le_trans _ (ho j)
    exact sum_le_sum (fun i _ => expect_le_expect (fun x _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right hJ _) ((ha i).nonneg x)) (abs_nonneg _)))
  have hδ : 0 ≤ (J^d)^c - 1 := sub_nonneg.mpr (Real.one_le_rpow (one_le_pow₀ hJ) hc.le)
  have hh := projectIntervalBound f (indicator p (Finset.Icc 1 N)) t a (b j)
    ((J^d)^c - 1) hδ (rescaled_nonneg N p A) (interval_bounds p N)
    (dualTests_bound _ ht) (fun i => (ha i).nonneg) (equal_mean hN hp hr)
    (fun i => (ha i).local_excess hN hp hc hr (one_le_pow₀ hJ))
  refine hh.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hδ)
  linarith only [hmul, hsmall, he, hos, htpos]
end
end Green9
