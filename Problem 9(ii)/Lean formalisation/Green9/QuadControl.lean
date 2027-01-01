import Green9.QuadOffsets
import Green9.DefectIteration
import Green9.DefectStep

/-!
# A finite list of phases for all four-row defects

The list size depends on the complexity and hole tolerance alone.
-/
namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

def phaseCount (M L : ℕ) := 8*M^2 * ((M^16)^2 + M^2*(8*M^34)*L)

theorem quad_control (A : ZMod p → Finset (ZMod p)) (R C : ZMod p → ZMod p → ZMod p)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C) :
    ∃ (T : Finset (Quad A)) (D : Finset (ZMod p)), T.card ≤ 8*M^2 ∧
      D.card ≤ phaseCount M L ∧
      (∀ j ∈ T, fourFiber (quadF R j) 0 ⊆ D) ∧
      ∀ i : Quad A, ∃ j ∈ T,
        L * ((quadU i).filter fun k => quadF R i k - quadF R j k ∉ D).card ≤ p := by
  obtain ⟨T,P,ht,hg,ho⟩ := quad_offsets A R C hM hR hC hag L hL
  let V (j : Quad A) := fourFiber (quadF R j) 0 ∪ P j
  let D := T.biUnion V
  have hd (j) (hj : j ∈ T) : V j ⊆ D := fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩
  refine ⟨T,D,ht,?_,fun j hj => subset_union_left.trans (hd j hj),?_⟩
  · have hv (j) (hj : j ∈ T) : (V j).card ≤ (M^16)^2 + M^2*(8*M^34)*L :=
      (card_union_le _ _).trans (Nat.add_le_add (four_fiber_bound _ (hg j hj).1 _) (hg j hj).2)
    apply card_biUnion_le.trans
    apply (sum_le_sum hv).trans
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ht
  · intro i
    obtain ⟨j,hj,h⟩ := ho i
    rw [ZMod.card] at h
    refine ⟨j,hj,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) h⟩
    intro k hk
    obtain ⟨ha,hb⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨ha,fun hp => hb (hd j hj (mem_union_right _ hp))⟩

/-- Phase error at both endpoints of a translated template. -/
theorem template_variation (D : Finset (ZMod p)) (f g : ZMod p → ZMod p)
    (q : ZMod p) (m u : ℕ) (k : ZMod p) (δ η : ℝ)
    (hd : ∀ a ∈ D, phaseErr (q * a) ≤ δ) (hg : fourFiber g 0 ⊆ D)
    (hη : phaseErr ((m : ZMod p)^2 * q * (g q - g 0)) ≤ η)
    (hk : f k - g k ∈ D)
    (hk' : f (k + ((m : ZMod p)*q)*u) - g (k + ((m : ZMod p)*q)*u) ∈ D) :
    phaseErr (((m : ZMod p)*q) * (f (k + ((m : ZMod p)*q)*u) - f k)) ≤
      (u : ℝ)*η + m*(m:ℝ)*u*δ + 2*m*δ := by
  let k' := k + ((m : ZMod p)*q)*u
  have hc (a b) : phaseErr (q * (g (a+b) + g 0 - (g a + g b))) ≤ δ :=
    hd _ (hg ((mem_fourFiber _ _ _).mpr ⟨a+b,0,a,b,by simp,rfl⟩))
  have hi := defect_iteration g q δ hc m u k
  have bound (t : ZMod p) (ht : f t - g t ∈ D) :
      phaseErr (((m : ZMod p)*q)*(f t-g t)) ≤ (m : ℝ)*δ := by
    rw [mul_assoc]
    exact (phaseErr_nat_mul _ _).trans (mul_le_mul_of_nonneg_left (hd _ ht) (by positivity))
  change phaseErr (((m : ZMod p)*q)*(f k'-f k)) ≤ _
  rw [show ((m : ZMod p)*q)*(f k'-f k) = ((m : ZMod p)*q)*(g k'-g k) +
    (((m : ZMod p)*q)*(f k'-g k') - ((m : ZMod p)*q)*(f k-g k)) by ring]
  apply (phaseErr_add _ _).trans
  apply add_le_add
  · exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hη (by positivity)) le_rfl)
  · apply (phaseErr_sub _ _).trans
    apply (add_le_add (bound k' hk') (bound k hk)).trans
    exact le_of_eq (by ring)
end Green9
