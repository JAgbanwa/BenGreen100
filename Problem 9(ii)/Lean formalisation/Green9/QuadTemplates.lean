import Green9.Corrections

/-!
# Templates for additive quadruples of rows

The defect of four rows on their common domain belongs to the fibre
above zero of the column's signed fourfold graph. This bounds the number
of visible heights, so the template lemma applies to all quadruples
whose common domain occupies at least half the group.
-/

namespace Green9
open Finset

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- Additive quadruples with a common domain of density at least one half. -/
abbrev Quad (A : G → Finset G) :=
  {z : G × G × G × G // z.1 + z.2.1 = z.2.2.1 + z.2.2.2 ∧
    Fintype.card G ≤ 2 * (A z.1 ∩ A z.2.1 ∩ A z.2.2.1 ∩ A z.2.2.2).card}

/-- The signed sum of the four extended rows. -/
def quadF {A : G → Finset G} (R : G → G → G) (i : Quad A) : G → G :=
  R i.val.1 + R i.val.2.1 - (R i.val.2.2.1 + R i.val.2.2.2)

/-- The columns where all four rows are specified. -/
def quadU {A : G → Finset G} (i : Quad A) : Finset G :=
  A i.val.1 ∩ A i.val.2.1 ∩ A i.val.2.2.1 ∩ A i.val.2.2.2

/-- A set containing all specified defects at the given column. -/
def quadE (C : G → G → G) (k : G) : Finset G := fourFiber (C k) 0

theorem quad_mem {A : G → Finset G} {R C : G → G → G} (hag : AgreeOn A R C)
    (i : Quad A) (k : G) (hk : k ∈ quadU i) : quadF R i k ∈ quadE C k := by
  obtain ⟨⟨a,b,c,d⟩, he, _⟩ := i
  simp only [quadU, mem_inter] at hk
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hk
  refine (mem_fourFiber _ _ _).mpr ⟨a,b,c,d,sub_eq_zero.mpr he,?_⟩
  simp only [quadF, Pi.sub_apply, Pi.add_apply, hag _ _ ha, hag _ _ hb, hag _ _ hc, hag _ _ hd]

theorem quadE_card {M : ℕ} {C : G → G → G} (hC : Lines M C) (k : G) :
    (quadE C k).card ≤ M^2 := four_fiber_bound (C k) (hC k) 0

private theorem quad_signed {A : G → Finset G} {R : G → G → G} {M : ℕ}
    (hR : Lines M R) (i : Quad A) : SignedGraphSum 4 (M^2) (quadF R i) := by
  have hline (a : G) : (graphFourfold (R a)).card ≤ M^2 * Fintype.card G :=
    (hR a).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) M))
  obtain ⟨⟨a,b,c,d⟩, _⟩ := i
  refine ⟨4, le_rfl, ![R a, R b, R c, R d], ![false,false,true,true], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hline a
    · exact hline b
    · exact hline c
    · exact hline d
  · simp [quadF, Fin.sum_univ_four]
    abel

/-- All offsets are bounded on the entire group, including columns
outside the common domain of the rows. -/
theorem quad_templates (A : G → Finset G) (R C : G → G → G) {M : ℕ}
    (hM : 0 < M) (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C) :
    ∃ T : Finset (Quad A), T.card ≤ 8*M^2 ∧
      (∀ j ∈ T, (graphFourfold (quadF R j)).card ≤ M^16 * Fintype.card G) ∧
      ∀ i : Quad A, ∃ j ∈ T, (univ.image (quadF R i - quadF R j)).card ≤ 8*M^34 := by
  have hm (k : G) : (activeHeights (quadF R) (quadU (A := A)) k).card ≤ M^2 := by
    refine le_trans (card_le_card ?_) (quadE_card hC k)
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact quad_mem hag i k (mem_filter.mp hi).2
  obtain ⟨T,ht,hg,ho⟩ := signed_sum_templates (quadF R) (quadU (A := A))
    (by decide : 0 < 2) (by positivity : 0 < M^2)
    (quad_signed hR) (fun i => i.property.2) hm
  refine ⟨T, ht.trans_eq (by ring), fun j hj => (hg j hj).trans_eq (by ring), ?_⟩
  intro i
  obtain ⟨j,hj,hij⟩ := ho i
  exact ⟨j, hj, hij.trans_eq (by ring)⟩

end Green9
