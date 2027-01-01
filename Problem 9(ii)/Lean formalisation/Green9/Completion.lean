import Green9.Patch
import Green9.ShiftAssignment
import Green9.ThickColumns
import Green9.TransposeSelection
import Green9.Retention
import Green9.Holes

/-!
# Completion in two directions

The second pass works on the transpose. Its retained lines are almost
all of the thick columns from the first pass. The loss of old entries
therefore depends on the initial density alone, even when the final
number of holes must be very small.
-/
namespace Green9
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def passCost (M D B L : ℕ) := patchCost M B (2*(L*D)+1)

theorem one_pass (A : G → Finset G) (R C : G → G → G) (H K : Finset G)
    (M D B L : ℕ) (hM : 0 < M) (hd : 1 ≤ D) (hb : 1 ≤ B) (hl : 1 ≤ L)
    (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C)
    (hh : Fintype.card G ≤ D * H.card)
    (hgood : ∀ b ∈ H, ∀ k ∈ K, Fintype.card G ≤ D *
      (H.filter (fun a => k ∈ A a ∧ Fintype.card G ≤ B * (A a ∩ A b).card)).card) :
    ∃ (A' : G → Finset G) (R' C' : G → G → G),
      Lines (passCost M D B L) R' ∧ Lines (passCost M D B L) C' ∧ AgreeOn A' R' C' ∧
      L * (∑ h, (K \ A' h).card) ≤ 2 * Fintype.card G * K.card ∧
      (∀ h ∈ H, ∀ k ∈ A h, k ∈ A' h ∧ R' h k = R h k) := by
  obtain ⟨T,b,U,hz,ht,hb',hbt,_,hu,hm⟩ := shift_assignment H K A D B L hd hb hl hh hgood
  obtain ⟨A',R',C',h₁,h₂,h₃,h₄,h₅⟩ := patch A R C H T b U hM hb hR hC hag hz ht hb' hbt hu
  refine ⟨A',R',C',h₁,h₂,h₃,le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) hm,h₅⟩
  intro h _
  exact card_le_card (sdiff_subset_sdiff (Subset.refl _) (h₄ h))

def completionCost (M D L : ℕ) :=
  passCost (passCost M (16*D^2) (16*D^2*(16*D^2)) L) (4*(8*D^2)) 2 L

theorem completionCost_pos {M D L : ℕ} (hm : 0 < M) : 0 < completionCost M D L :=
  patchCost_pos (patchCost_pos hm)

/-- Complete a dense partial matrix. A proportion at least 1/(16 D²) of
the whole square is retained from the input. At most 10/L of the square
is left uncovered. Both orientations have polynomial line bounds. -/
theorem complete_matrix (A : G → Finset G) (R C : G → G → G) (M D L : ℕ)
    (hm : 0 < M) (hd : 1 ≤ D) (hl : 128*D^2 ≤ L)
    (hden : (Fintype.card G)^2 ≤ D * ∑ h, (A h).card)
    (hrows : ∀ a, (A a).Nonempty → Fintype.card G ≤ D * (A a).card)
    (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C) :
    ∃ (B : G → Finset G) (R' C' : G → G → G),
      Lines (completionCost M D L) R' ∧ Lines (completionCost M D L) C' ∧
      AgreeOn B R' C' ∧
      L * (∑ h, (univ \ B h).card) ≤ 10 * (Fintype.card G)^2 ∧
      (Fintype.card G)^2 ≤ (16*D^2) *
        (∑ a, ((A a ∩ B a).filter (fun k => R' a k = R a k)).card) := by
  have hl' : 32 ≤ L := by nlinarith
  obtain ⟨H,K,hh,hk,hret,hgood⟩ := thick_columns A D hd hden hrows
  obtain ⟨A₁,R₁,C₁,hr₁,hc₁,ha₁,hm₁,hk₁⟩ :=
    one_pass A R C H K M _ _ L hm (by apply Nat.succ_le_of_lt; positivity) (by apply Nat.succ_le_of_lt; positivity) (by omega) hR hC hag hh hgood
  obtain ⟨H₂,Y,_,hh₂,hmK,hmY,hgood₂⟩ :=
    transpose_selection A₁ K _ L (by apply Nat.succ_le_of_lt; positivity) hl' hk hm₁
  have hag₁ : AgreeOn (trDom A₁) C₁ R₁ :=
    fun k a hak => (ha₁ a k (mem_filter.mp hak).2).symm
  obtain ⟨A₂,R₂,C₂,hr₂,hc₂,ha₂,hm₂,hk₂⟩ :=
    one_pass _ _ _ H₂ Y _ _ _ L (patchCost_pos hm) (by apply Nat.succ_le_of_lt; positivity) (by decide)
      (by omega) hc₁ hr₁ hag₁ hh₂ hgood₂
  refine ⟨trDom A₂,C₂,R₂,hc₂,hr₂,fun a k h => (ha₂ k a (mem_filter.mp h).2).symm,
    holes_count A₂ Y L hmY hm₂,retained_count A _ R C₂ H K H₂ D L hd hl hret hmK ?_⟩
  intro a ha k hk' hk₂'
  obtain ⟨hak,he⟩ := hk₁ a ha k hk'
  obtain ⟨hka,he'⟩ := hk₂ k hk₂' a (mem_filter.mpr ⟨mem_univ _,hak⟩)
  exact ⟨mem_filter.mpr ⟨mem_univ _,hka⟩, (ha₂ k a hka).symm.trans
    (he'.trans ((ha₁ a k hak).symm.trans he))⟩

end Green9
