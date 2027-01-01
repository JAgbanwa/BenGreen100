import Green9.Extension
import Green9.Templates
import Green9.PatchBound

/-!
# Realising extended rows as functions

A full graph chooses a unique height at every first coordinate, and its
twofold sum minus twofold sum controls the corresponding function. Empty
rows may be filled with the zero function.
-/

namespace Green9
open Finset
open scoped Pointwise

private theorem function_of_extension {G : Type} [Fintype G] [AddCommGroup G]
    [DecidableEq G] {A B : Finset (G × G)} {K : ℝ} (h : FullExtension A B K) :
    ∃ f : G → G, (graphFourfold f).card ≤ (⌈K^4⌉₊ + 1) * Fintype.card G ∧
      ∀ x y, (x, y) ∈ A → f x = y := by
  obtain ⟨hab, hinj, hcard, hsum⟩ := h
  have hall : B.image Prod.fst = univ := eq_univ_of_card _
    ((card_image_of_injOn hinj).trans hcard)
  have he (x : G) : ∃ y, (x, y) ∈ B := by
    obtain ⟨⟨a, b⟩, hb, rfl⟩ := mem_image.mp (hall.symm ▸ mem_univ x : x ∈ B.image Prod.fst)
    exact ⟨b, hb⟩
  choose f hf using he
  refine ⟨f, ?_, fun x y hxy => congrArg Prod.snd (hinj (hf x) (hab hxy) rfl)⟩
  have hsub : graphFourfold f ⊆ (2 : ℕ) • B - (2 : ℕ) • B := by
    rw [two_nsmul]
    intro z hz
    obtain ⟨⟨a,b,c,d⟩, _, rfl⟩ := mem_image.mp hz
    exact sub_mem_sub (add_mem_add (hf a) (hf b)) (add_mem_add (hf c) (hf d))
  refine (card_le_card hsub).trans ?_
  have hK : K^(2+2 : ℕ) ≤ ((⌈K^4⌉₊ + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact_mod_cast (hsum 2 2).1.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

theorem row_functions {p : ℕ} [NeZero p] {S : ℝ} (hS : 128 ≤ S)
    (r : ZMod p → ZMod p → ZMod p) (V : Finset (ZMod p × ZMod p))
    (hg : GoodRows (S^17000) (1 / S^1100) r V) :
    ∃ f : ZMod p → ZMod p → ZMod p,
      (∀ i, (graphFourfold (f i)).card ≤ (⌈(extensionCost S)^4⌉₊ + 1) * p) ∧
      (∀ i k, (i,k) ∈ V → f i k = r i k) := by
  have he (i : ZMod p) : ∃ g : ZMod p → ZMod p,
      (graphFourfold g).card ≤ (⌈(extensionCost S)^4⌉₊ + 1) * p ∧
      ∀ k, (i,k) ∈ V → g k = r i k := by
    have hrow (k : ZMod p) (hk : (i,k) ∈ V) : (k,r i k) ∈ row r V i :=
      mem_filter.mpr ⟨mem_univ _, hk, rfl⟩
    by_cases h : (row r V i).Nonempty
    · obtain ⟨B,hB⟩ := extend_rows hS r V hg i h
      obtain ⟨g,hg',he⟩ := function_of_extension hB
      rw [ZMod.card] at hg'
      exact ⟨g, hg', fun k hk => he k _ (hrow k hk)⟩
    · refine ⟨fun _ => 0, ?_, fun k hk => (h ⟨_,hrow k hk⟩).elim⟩
      refine (zero_fourfold (G := ZMod p)).trans ?_
      rw [ZMod.card, Nat.succ_mul]
      exact Nat.le_add_left _ _
  choose f hf using he
  exact ⟨f, fun i => (hf i).1, fun i => (hf i).2⟩

end Green9
