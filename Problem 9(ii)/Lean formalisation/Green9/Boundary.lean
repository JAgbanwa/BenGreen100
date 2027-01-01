import Green9.BoxLinear
import Green9.Corrections

namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

noncomputable def boundaryBad (R C : ZMod p → ZMod p → ZMod p) (q : ZMod p)
    (t u : ℕ) (d : ℝ) :=
  univ.filter (fun z : ZMod p × ZMod p => d < phaseErr (q *
    (R (z.1+q*t) (z.2+q*u) - (C z.2 (z.1+q*t) + R z.1 (z.2+q*u) - R z.1 z.2))))

/-- Replacing one corner by the column extension only introduces a translated
copy of the holes in the domain of agreement. -/
theorem boundary_bad (A : ZMod p → Finset (ZMod p)) (R C : ZMod p → ZMod p → ZMod p)
    (q : ZMod p) (t u L : ℕ) (d : ℝ) (hag : AgreeOn A R C)
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10*p^2)
    (hb : L * (clusterBad (boxPhase R q t u) d 0).card ≤ 884*p^2) :
    L * (boundaryBad R C q t u d).card ≤ 894*p^2 := by
  let T := univ.filter (fun z : ZMod p × ZMod p => z.2 ∈ univ \ A (z.1 + q*t))
  have hc : T.card = ∑ h, (univ \ A h).card := by
    calc
      _ = ∑ z : ZMod p × ZMod p, if z.2 ∈ univ \ A (z.1 + q*t) then 1 else 0 := by
        simp only [T, sum_boole, Nat.cast_id]
      _ = ∑ h, (univ \ A (h + q*t)).card := by
        rw [Fintype.sum_prod_type]
        simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
      _ = _ := Equiv.sum_comp (Equiv.addRight (q*t)) (fun h => (univ \ A h).card)
  have hs : boundaryBad R C q t u d ⊆ clusterBad (boxPhase R q t u) d 0 ∪ T := by
    intro z hz
    by_cases h : z.2 ∈ A (z.1 + q*t)
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he : boxPhase R q t u z.1 z.2 - 0 = q *
          (R (z.1+q*t) (z.2+q*u) - (C z.2 (z.1+q*t) + R z.1 (z.2+q*u) - R z.1 z.2)) := by
        unfold boxPhase mixed
        rw [hag _ _ h, sub_zero]
        congr 1
        abel
      rw [he]
      exact (mem_filter.mp hz).2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  rw [hc, Nat.mul_add]
  exact (Nat.add_le_add hb hm).trans_eq (by ring)

end Green9
