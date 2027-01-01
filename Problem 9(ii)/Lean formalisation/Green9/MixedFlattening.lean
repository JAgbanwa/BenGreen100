import Green9.PowerHits
import Green9.BoxDilation
import Green9.BoxBudget

/-!
# Simultaneous flattening of mixed differences

Given the matrix complexity, the number of matrices, a box side length
and a tolerance, one bound on the step works over all moduli. The bound
depends on all four parameters and on the hole parameter. Its rate of
growth matters for applications to long progressions.
-/
namespace Green9
open Finset

/-- All the quantifiers over matrices and moduli follow the step bound.
For a prime p larger than Q the resulting positive step is nonzero modulo p.
The exceptional 884/L fraction is counted separately at each displacement. -/
theorem mixed_flattening (M L n N : ℕ) (hM : 0 < M) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ {p : ℕ} [NeZero p] {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ (A : ι → ZMod p → Finset (ZMod p)) (R C : ι → ZMod p → ZMod p → ZMod p),
      (∀ i, Lines M (R i)) → (∀ i, Lines M (C i)) →
      (∀ i, AgreeOn (A i) (R i) (C i)) →
      (∀ i, L * (∑ h, (univ \ A i h).card) ≤ 10*p^2) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ Q ∧ ∀ i t u, t ≤ N → u ≤ N →
        L * (clusterBad (boxPhase (R i) s t u) ε 0).card ≤ 884*p^2 := by
  obtain ⟨η,hη,h₁⟩ := error_share (by positivity : 0 < ε/2) (by positivity : 0 ≤ (N:ℝ)*N)
  obtain ⟨r₀,hr₀⟩ := cube_hits n η hη
  have ha := amp_nonneg r₀ N
  obtain ⟨ξ,hξ,h₂⟩ := error_share (by positivity : 0 < ε/4)
    (by positivity : 0 ≤ amp r₀ N * 2 * ((r₀*N:ℕ):ℝ))
  obtain ⟨B,hB⟩ := square_hits (n*(16*M^2)) ξ hξ
  obtain ⟨H,hH,h₃⟩ := error_height (by positivity : 0 < ε/4)
    (by positivity : 0 ≤ amp r₀ N * 2 * ((B:ℝ)*B*((r₀*N:ℕ):ℝ) + 2*B))
  refine ⟨r₀*(B*H^(n*(2*phaseCount M L))),?_⟩
  intro p hp ι hι hn A R C hR hC hag hm
  obtain ⟨q,S,hq,hq',hs,hbox⟩ := simultaneous_boxes A R C hM hL hH hR hC hag hm
  obtain ⟨m,hm₁,hm₂,hζ⟩ := hB S (hs.trans (Nat.mul_le_mul_right _ hn))
  obtain ⟨β,hβ⟩ := hbox m (r₀*N)
  obtain ⟨r,hr₁,hr₂,hr⟩ := hr₀ (univ.image β) (card_image_le.trans (card_univ.le.trans hn))
  have hq'' := hq'.trans (Nat.pow_le_pow_right (by omega : 0 < H) (Nat.mul_le_mul_right _ hn))
  refine ⟨r*(m*q),Nat.mul_pos hr₁ (Nat.mul_pos hm₁ hq),
    Nat.mul_le_mul hr₂ (Nat.mul_le_mul hm₂ hq''),?_⟩
  intro i t u ht hu
  have hc := hβ i (r*t) (r*u) (Nat.mul_le_mul hr₂ ht) (Nat.mul_le_mul hr₂ hu)
  have he' := (le_maxPhase (univ.image β) r 3 (mem_image_of_mem β (mem_univ i))).trans hr
  rw [Nat.cast_mul, Nat.cast_mul]
  exact box_dilation (R i) ((m:ZMod p)*q) (β i) r t u L _ η ε hc he'
    (dilation_budget hr₂ hm₂ ht hu (maxPhase_nonneg S m 2) hζ hη.le h₁ h₂ h₃)

end Green9
