import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
Basic definitions for Ben Green's Problem 9(ii). We use the interval [1,N].
Positive differences suffice since a decreasing progression can be reversed.
-/
namespace Green9
noncomputable section

def APFree (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, (∀ i : ℕ, i < 5 → a + i*d ∈ A) → d = 0

def weight (c : ℝ) (N : ℕ) (A : Finset ℕ) : ℝ :=
  ((A.card : ℝ) / N) * (Real.log (2 * (N : ℝ))) ^ c

def IsRecord (c : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ APFree A ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N →
  ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 m → APFree B → weight c m B ≤ weight c N A

def indicator (p : ℕ) [NeZero p] (A : Finset ℕ) (x : ZMod p) : ℝ :=
  if x.val ∈ A then 1 else 0

def count (p : ℕ) [NeZero p] (f : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p,
    f x * f (x + d) * f (x + 2*d) * f (x + 3*d) * f (x + 4*d)

def normalizedCount (p : ℕ) [NeZero p] (f : ZMod p → ℝ) : ℝ :=
  count p f / (p : ℝ)^2

/-- Uniform inequality on all admissible sets, equivalent to the bound for r₅. -/
def Problem9ii : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → APFree A →
    (A.card : ℝ) ≤ C * N / (Real.log N) ^ c

end
end Green9
