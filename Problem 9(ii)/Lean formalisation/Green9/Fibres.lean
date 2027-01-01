import Green9.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Green9.RowSelection
import Green9.Prune

/-!
# Vertical fibres of a graph

Translating a fixed fibre by points of a graph gives disjoint translates,
since the first coordinate recovers the translating point.
-/

namespace Green9
open Finset
open scoped Pointwise

theorem vertical_fibre {G : Type} [AddCommGroup G] [DecidableEq G]
    (B : Finset (G × G)) (hinj : Set.InjOn Prod.fst (B : Set (G × G)))
    (m n : ℕ) (x : G) :
    ((((m • B) - (n • B)).filter (fun z => z.1 = x)).card * B.card) ≤
      (((m+1) • B) - (n • B)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : (G × G) × (G × G) => z.1 + z.2)
  · rintro ⟨z, b⟩ h
    obtain ⟨hz, hb⟩ := mem_product.mp h
    obtain ⟨a, ha, c, hc, he⟩ := mem_sub.mp (mem_filter.mp hz).1
    change a - c = z at he
    change z + b ∈ (m+1) • B - n • B
    rw [← he, succ_nsmul]
    exact mem_sub.mpr ⟨a + b, add_mem_add ha hb, c, hc, by abel⟩
  · rintro ⟨z, b⟩ h ⟨z', b'⟩ h' he
    obtain ⟨hz, hb⟩ := mem_product.mp h
    obtain ⟨hz', hb'⟩ := mem_product.mp h'
    change z + b = z' + b' at he
    have hfst : z.1 + b.1 = z'.1 + b'.1 := congrArg Prod.fst he
    have hx : z.1 = x := (mem_filter.mp hz).2
    have hx' : z'.1 = x := (mem_filter.mp hz').2
    rw [hx, hx'] at hfst
    have hbb : b = b' := hinj hb hb' (add_left_cancel hfst)
    subst b'
    exact Prod.ext (add_right_cancel he) rfl

theorem row_inj {p : ℕ} [NeZero p] (r : ZMod p → ZMod p → ZMod p)
    (V : Finset (ZMod p × ZMod p)) (i : ZMod p) :
    Set.InjOn Prod.fst (row r V i : Set (ZMod p × ZMod p)) := by
  intro z hz w hw h
  have hz' : r i z.1 = z.2 := (mem_filter.mp hz).2.2
  have hw' : r i w.1 = w.2 := (mem_filter.mp hw).2.2
  exact Prod.ext h (hz'.symm.trans ((congrArg (r i) h).trans hw'))

theorem row_degree {p : ℕ} [NeZero p] (r : ZMod p → ZMod p → ZMod p)
    (V : Finset (ZMod p × ZMod p)) (i : ZMod p) :
    (row r V i).card = degree V i := by
  unfold degree
  refine card_bij (fun z _ => (i, z.1)) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).2.1, rfl⟩
  · intro z hz w hw he
    exact row_inj r V i hz hw (congrArg Prod.snd he)
  · rintro ⟨x, y⟩ hz
    obtain ⟨hV, hx⟩ := mem_filter.mp hz
    change x = i at hx
    subst x
    exact ⟨(y, r i y), mem_filter.mpr ⟨mem_univ _, hV, rfl⟩, rfl⟩

end Green9
