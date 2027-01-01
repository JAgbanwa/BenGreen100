import Green9.QuadComparison
import Green9.Holes

/-!
# Controlling a mixed difference in both orientations

The list D consists of constants and template defects. For each q the
list W(q) contains all the template increments times q. In both cases
the bound on the number of frequencies is independent of the prime.
-/
namespace Green9
open Finset
noncomputable section
variable {p : ℕ} [NeZero p]

theorem transpose_misses {G : Type} [Fintype G] [DecidableEq G] (A : G → Finset G) :
    ∑ h, (univ \ trDom A h).card = ∑ k, (univ \ A k).card := by
  have hc (s t : Finset G) : (s \ t).card = ∑ a ∈ s, if a ∉ t then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp
  simp only [hc]
  rw [sum_comm]
  simp [trDom]

def variation (m u : ℕ) (δ η : ℝ) : ℝ :=
  (u : ℝ)*η + m*(m:ℝ)*u*δ + 2*m*δ

lemma variation_mono {m u n : ℕ} {δ η : ℝ}
    (hu : u ≤ n) (hd : 0 ≤ δ) (he : 0 ≤ η) : variation m u δ η ≤ variation m n δ η := by
  have hu' : (u : ℝ) ≤ n := by exact_mod_cast hu
  unfold variation
  gcongr

def singleControl (R : ZMod p → ZMod p → ZMod p) (L : ℕ)
    (D : Finset (ZMod p)) (W : ZMod p → Finset (ZMod p)) : Prop :=
  ∀ (q x : ZMod p) (m u : ℕ) (δ η d : ℝ), (∀ a ∈ D, phaseErr (q * a) ≤ δ) →
    (∀ a ∈ W q, phaseErr ((m : ZMod p)^2 * a) ≤ η) →
    variation m u δ η ≤ d → Compared R L ((m : ZMod p)*q) x ((m : ZMod p)*q*u) d

theorem one_list (A : ZMod p → Finset (ZMod p)) (R C : ZMod p → ZMod p → ZMod p)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C)
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card (ZMod p))^2) :
    ∃ (D : Finset (ZMod p)) (W : ZMod p → Finset (ZMod p)),
      D.card ≤ phaseCount M L ∧ (∀ q, (W q).card ≤ 8*M^2) ∧ singleControl R L D W := by
  obtain ⟨T,D,ht,hd,hf,ho⟩ := quad_control A R C hM hL hR hC hag
  let W (q : ZMod p) := T.image fun i => q * (quadF R i q - quadF R i 0)
  refine ⟨D,W,hd,fun _ => card_image_le.trans ht,?_⟩
  intro q x m u δ η d hδ hη hb
  refine quad_comparison A R hm T D hf ho q x m u δ η d hδ ?_ hb
  intro j hj
  rw [mul_assoc]
  exact hη _ (mem_image_of_mem _ hj)

def bothControl (R : ZMod p → ZMod p → ZMod p) (L : ℕ)
    (D : Finset (ZMod p)) (W : ZMod p → Finset (ZMod p)) : Prop :=
  ∀ (q : ZMod p) (m n : ℕ) (δ η : ℝ), 0 ≤ δ → 0 ≤ η →
    (∀ a ∈ D, phaseErr (q * a) ≤ δ) → (∀ a ∈ W q, phaseErr ((m : ZMod p)^2 * a) ≤ η) →
    ∀ t u : ℕ, t ≤ n → u ≤ n → ∃ b,
      L * (clusterBad (fun h k => (m:ZMod p)*q *
        mixed R ((m:ZMod p)*q*t) ((m:ZMod p)*q*u) h k)
        (variation m n δ η + variation m n δ η) b).card ≤ 884*p^2

theorem both_lists (A : ZMod p → Finset (ZMod p)) (R C : ZMod p → ZMod p → ZMod p)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C)
    (hm : L * (∑ h, (univ \ A h).card) ≤ 10 * p^2) :
    ∃ (D : Finset (ZMod p)) (W : ZMod p → Finset (ZMod p)),
      D.card ≤ 2*phaseCount M L ∧ (∀ q, (W q).card ≤ 16*M^2) ∧ bothControl R L D W := by
  have hm : L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card (ZMod p))^2 := by rw [ZMod.card]; exact hm
  obtain ⟨D,W,hd,hw,h⟩ := one_list A R C hM hL hR hC hag hm
  have hag' : AgreeOn (trDom A) C R := fun k a hak => (hag a k (mem_filter.mp hak).2).symm
  obtain ⟨D',W',hd',hw',h'⟩ := one_list (trDom A) C R hM hL hC hR hag'
    (by rw [transpose_misses]; exact hm)
  refine ⟨D ∪ D',fun q => W q ∪ W' q, (card_union_le _ _).trans (by omega),?_,?_⟩
  · intro q
    exact (card_union_le _ _).trans (by have := hw q; have := hw' q; omega)
  · intro q m n δ η hδ hη hq hq' t u ht hu
    let r := (m : ZMod p)*q
    have ha := h q (r*t) m u δ η (variation m n δ η)
      (fun a ha => hq a (mem_union_left _ ha))
      (fun a ha => hq' a (mem_union_left _ ha)) (variation_mono hu hδ hη)
    have hb := h' q (r*u) m t δ η (variation m n δ η)
      (fun a ha => hq a (mem_union_right _ ha))
      (fun a ha => hq' a (mem_union_right _ ha)) (variation_mono ht hδ hη)
    exact concentration (fun a k => r * mixed R (r*t) (r*u) a k)
      (fun a k => r * mixed C (r*u) (r*t) a k) L _ ha hb
      (by simpa only [ZMod.card] using mixed_agree A R C (r*t) (r*u) r hag hm)

end
end Green9
