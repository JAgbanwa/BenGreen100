import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Order.Interval.Finset.Nat

/-!
Two statements for kernel comparison. No project modules are imported.
The first uses chord distance for the standard character of ZMod p.
The second quantifies directly over finite subsets of the interval.
-/

def PowerReturnClaim : Prop :=
  ∀ n d : ℕ, (d = 2 ∨ d = 3) → ∀ ε : ℝ, 0 < ε →
    ∀ p : ℕ, ∀ [NeZero p], ∀ F : Finset (ZMod p), F.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧
        t ≤ (100 + n + ⌈((n:ℝ) + 1) / ε⌉₊) ^ (11200000 * (n + 1)^2) ∧
        ∀ a ∈ F, ‖ZMod.stdAddChar ((t : ZMod p)^d * a) - 1‖ ≤ ε

def FiveTermClaim : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a d : ℕ, (∀ i : ℕ, i < 5 → a + i*d ∈ A) → d = 0) →
      (A.card : ℝ) ≤ C * N / (Real.log N) ^ c
