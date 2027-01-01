import Green9.MixedLists
import Green9.BoxLinear
import Green9.SimultaneousStep

/-!
# A simultaneous normal form for mixed phases

All matrices share the multiplier q. The finite set S controls the
quadratic errors for every subsequent dilation m. Each matrix then
contributes one coefficient β for the final cubic dilation.
-/
namespace Green9
open Finset
noncomputable section
variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

def boxRadius (m n H : ℕ) (η : ℝ) :=
  variation m n (32 / (H : ℝ)) η + variation m n (32 / (H : ℝ)) η

theorem simultaneous_boxes (A : ι → ZMod p → Finset (ZMod p))
    (R C : ι → ZMod p → ZMod p → ZMod p)
    {M L H : ℕ} (hM : 0 < M) (hL : 3*884 < L) (hH : 16 ≤ H)
    (hR : ∀ i, Lines M (R i)) (hC : ∀ i, Lines M (C i))
    (hag : ∀ i, AgreeOn (A i) (R i) (C i))
    (hm : ∀ i, L * (∑ h, (univ \ A i h).card) ≤ 10*p^2) :
    ∃ (q : ℕ) (S : Finset (ZMod p)),
      1 ≤ q ∧ q ≤ H^(Fintype.card ι * (2 * phaseCount M L)) ∧
      S.card ≤ Fintype.card ι * (16*M^2) ∧
      ∀ m n : ℕ, ∃ β : ι → ZMod p, ∀ i t u, t ≤ n → u ≤ n →
        L * (clusterBad (boxPhase (R i) ((m : ZMod p)*q) t u)
          ((1+3*(t:ℝ)+3*t*u)*boxRadius m n H (maxPhase S m 2))
          ((t : ZMod p)*u*β i)).card ≤ 884*p^2 := by
  choose D W hd hw ht using fun i =>
    both_lists (A i) (R i) (C i) hM (by omega : 0 < L) (hR i) (hC i) (hag i) (hm i)
  obtain ⟨q,S,hq,hq',hs,h₁,h₂⟩ := common_step D W _ _ H hH hd hw
  refine ⟨q,S,hq,hq',hs,?_⟩
  intro m n
  have he := maxPhase_nonneg S m 2
  have hrad : 0 ≤ boxRadius m n H (maxPhase S m 2) := by
    unfold boxRadius variation
    positivity
  choose β hβ using fun i => box_linear (R i) ((m:ZMod p)*q) n L _ hrad hL
    (ht i q m n _ _ (by positivity : 0 ≤ 32/(H:ℝ)) he (h₁ i)
      (fun a ha => le_maxPhase S m 2 (h₂ i ha)))
  exact ⟨β,hβ⟩

end
end Green9
