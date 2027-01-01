import Green9.Basic
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# Extending a graph from a dense set to the whole group

Ruzsa covering on the first coordinate supplies a small family of translates
of the graph difference set. One additional translate contains the original
graph, so we can retain every prescribed value when choosing a section.
-/

namespace Green9
open Finset
open scoped Pointwise

theorem lift_graph {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset (G × G)) (hinj : Set.InjOn Prod.fst (A : Set (G × G)))
    (hne : A.Nonempty) (D : ℝ) (hd : (Fintype.card G : ℝ) ≤ D * A.card) :
    ∃ W B : Finset (G × G), (W.card : ℝ) ≤ D + 1 ∧ A ⊆ B ∧
      B ⊆ W + (A - A) ∧ Set.InjOn Prod.fst (B : Set (G × G)) ∧
      B.card = Fintype.card G := by
  let P := A.image Prod.fst
  have hp : P.card = A.card := card_image_of_injOn hinj
  have hcover : ((univ + P).card : ℝ) ≤ D * P.card := by
    rw [hp]
    exact (Nat.cast_le.mpr (card_le_univ (univ + P))).trans hd
  obtain ⟨T, _, hT, hsub⟩ := ruzsa_covering_add (hne.image Prod.fst) hcover
  obtain ⟨a, ha⟩ := hne
  let W := insert a (T.image fun x => (x, (0 : G)))
  have hw : (W.card : ℝ) ≤ D + 1 := by
    have hc : W.card ≤ T.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add, Nat.cast_one]; exact add_le_add hT le_rfl)
  have section_exists (x : G) : ∃ z : G × G, z.1 = x ∧ z ∈ W + (A - A) ∧
      (x ∈ P → z ∈ A) := by
    by_cases hx : x ∈ P
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      refine ⟨z, rfl, ?_, fun _ => hz⟩
      exact mem_add.mpr ⟨a, mem_insert_self _ _, z - a, sub_mem_sub hz ha,
        add_sub_cancel _ _⟩
    · obtain ⟨t, ht, y, hy, rfl⟩ := mem_add.mp (hsub (mem_univ x))
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
      refine ⟨(t, 0) + (b - c), rfl, ?_, fun h => (hx h).elim⟩
      exact add_mem_add (mem_insert_of_mem (mem_image_of_mem _ ht)) (sub_mem_sub hb hc)
  choose f hf using section_exists
  refine ⟨W, univ.image f, hw, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine mem_image.mpr ⟨z.1, mem_univ _, ?_⟩
    exact hinj ((hf z.1).2.2 (mem_image_of_mem _ hz)) hz (hf z.1).1
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact (hf x).2.1
  · intro z hz w hw' hzw
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hw'
    exact congrArg f ((hf x).1.symm.trans (hzw.trans (hf y).1))
  · have hf_inj : Function.Injective f := Function.LeftInverse.injective
      (show Function.LeftInverse Prod.fst f from fun x => (hf x).1)
    rw [card_image_of_injective _ hf_inj, card_univ]

end Green9
