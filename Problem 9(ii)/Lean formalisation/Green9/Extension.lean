import Green9.GraphReduction
import Green9.LiftGraph
import Green9.Sumset
import Green9.Fibres

/-!
# Extending a single frequency graph

Each nonempty row or column of a graph test can be extended separately.
All signed sumsets of the extension have explicit cardinality and fibre
bounds. A simultaneous extension of the matrix would require more.
-/

namespace Green9
noncomputable section
open Finset
open scoped Pointwise

/-- A graph with one point above each first coordinate and controlled
iterated sums and differences. -/
def FullExtension {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A B : Finset (G × G)) (K : ℝ) : Prop :=
  A ⊆ B ∧ Set.InjOn Prod.fst (B : Set (G × G)) ∧ B.card = Fintype.card G ∧
  ∀ m n : ℕ, (((m • B) - (n • B)).card : ℝ) ≤ K^(m+n) * Fintype.card G ∧
    ∀ x : G, ((((m • B) - (n • B)).filter (fun z => z.1 = x)).card : ℝ) ≤
      K^(m+1+n)

theorem extend_graph {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset (G × G)) (hinj : Set.InjOn Prod.fst (A : Set (G × G))) (ha : A.Nonempty)
    {D L : ℝ} (hd : ((A+A).card : ℝ) ≤ D * A.card)
    (hl : (Fintype.card G : ℝ) ≤ L * A.card) :
    ∃ B, FullExtension A B ((L+1)^2 * D^4) := by
  obtain ⟨W,B,hw,hab,hbw,hi,hb⟩ := lift_graph A hinj ha L hl
  have hsum := lifted_doubling ha hd hw hbw hab
  have hne := ha.mono hab
  have hpos : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hne
  refine ⟨B,hab,hi,hb,?_⟩
  intro m n
  constructor
  · rw [← hb]
    exact iterated_bound hne hsum m n
  intro x
  apply le_of_mul_le_mul_right _ hpos
  have h := vertical_fibre B hi m n x
  refine le_trans ?_ (iterated_bound hne hsum (m+1) n)
  exact_mod_cast h

/-- A polynomial in S bounding the doubling of a full extension. -/
def extensionCost (S : ℝ) : ℝ := (S^1100+1)^2 * (S^18100)^4

variable {p : ℕ} [NeZero p] {S : ℝ}

theorem extend_rows (hS : 128 ≤ S) (r : ZMod p → ZMod p → ZMod p)
    (V : Finset (ZMod p × ZMod p)) (hg : GoodRows (S^17000) (1 / S^1100) r V)
    (i : ZMod p) (h : (row r V i).Nonempty) :
    ∃ B, FullExtension (row r V i) B (extensionCost S) := by
  have hs : 0 < S := by linarith
  have hne : degree V i ≠ 0 := by
    rw [← row_degree r V i]
    exact (card_pos.mpr h).ne'
  have den := (hg i).1.resolve_left hne
  rw [← row_degree r V i, one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity),
    mul_comm] at den
  have hd : ((row r V i + row r V i).card : ℝ) ≤ S^18100 * (row r V i).card := by
    refine (hg i).2.trans ?_
    rw [show (18100:ℕ) = 17000 + 1100 by decide, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left den (by positivity)
  have hl : (Fintype.card (ZMod p) : ℝ) ≤ S^1100 * (row r V i).card := by
    rw [ZMod.card]
    exact den
  exact extend_graph _ (row_inj r V i) h hd hl

end
end Green9
