import Green9.CompletedPieces
import Green9.CompletedAverage
import Green9.RowFunctions

/-!
# Pointwise approximation of graph tests by completed matrices

The parameter B controls the pointwise error. L may be increased
independently to reduce the number of holes.
-/
namespace Green9
noncomputable section
open Finset
variable {p : ℕ} [NeZero p] {S : ℝ}

def lineCost (S : ℝ) (B L : ℕ) :=
  completionCost (⌈(extensionCost S)^4⌉₊ + 1) (2*B) L

theorem lineCost_pos (S : ℝ) (B L : ℕ) : 0 < lineCost S B L :=
  completionCost_pos (Nat.succ_pos _)

/-- The coefficient vanishes outside the agreement domain. -/
def CompletedTest (D L : ℕ) (T : ZMod p → ℝ) : Prop :=
  ∃ (f : ZMod p → ℝ) (R C : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (A : ZMod p → Finset (ZMod p)),
    (∀ x, |f x| ≤ 1) ∧ (∀ h k, ‖c h k‖ ≤ 1) ∧ Lines D R ∧ Lines D C ∧
    AgreeOn A R C ∧ L * (∑ h, (univ \ A h).card) ≤ 10 * p^2 ∧
    (∀ h k, k ∉ A h → c h k = 0) ∧ T = graphAverage f R c

theorem graph_completion {T : ZMod p → ℝ} (hT : GraphTest S T)
    (hS : 128 ≤ S) (B L : ℕ) (hb : 1 ≤ B) (hl : 128*(2*B)^2 ≤ L) :
    ∃ T' : Fin (16*(2*B)^2) → ZMod p → ℝ,
      (∀ i, CompletedTest (lineCost S B L) L (T' i)) ∧
      ∀ x, |T x - ∑ i, T' i x| ≤ 1 / (B : ℝ) := by
  obtain ⟨f,r,c,V,hf,hc,h₁,h₂,rfl⟩ := hT
  obtain ⟨R,hR,hr⟩ := row_functions hS _ _ h₁
  obtain ⟨C,hC,hc'⟩ := row_functions hS _ _ h₂
  let M := ⌈(extensionCost S)^4⌉₊ + 1
  have ha (a k) (h : (a,k) ∈ V) : R a k = r a k ∧ C k a = r a k :=
    ⟨hr _ _ h,hc' _ _ (mem_image.mpr ⟨(a,k),h,rfl⟩)⟩
  have hR' : Lines M R := by unfold Lines; rw [ZMod.card]; exact hR
  have hC' : Lines M C := by unfold Lines; rw [ZMod.card]; exact hC
  obtain ⟨U,E,hu,he,hpart⟩ := completed_pieces r R C V M B L (Nat.succ_pos _) hb hl hR' hC' ha
  unfold Completed at hu
  choose A R' C' hh using hu
  refine ⟨fun i => graphAverage f (R' i) (mask c (U i)),?_,?_⟩
  · intro i
    obtain ⟨hr',hc'',hag,hm,hu'⟩ := hh i
    rw [ZMod.card] at hm
    refine ⟨f,R' i,C' i,mask c (U i),A i,hf,?_,hr',hc'',hag,hm,?_,rfl⟩
    · intro h k
      unfold mask
      split
      · exact hc _ _
      · simp
    · intro h k hnot
      exact if_neg fun hk => hnot (hu' h k hk).1
  · intro x
    apply (completed_average f r c hf hc E V U R' hpart
      (fun i a k hk => ((hh i).2.2.2.2 a k hk).2) x).trans
    rw [ZMod.card] at he
    have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
    rw [div_le_iff₀ (by positivity)]
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using he

end
end Green9
