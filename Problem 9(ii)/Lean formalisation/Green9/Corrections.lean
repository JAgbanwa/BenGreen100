import Green9.Templates

/-!
For a fixed difference of row indices, the differences of two extended
rows have only a bounded number of templates. The column extensions
supply the multiplicity bound on each overlap.
-/
namespace Green9
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def Lines (M : ℕ) (R : G → G → G) : Prop :=
  ∀ a, (graphFourfold (R a)).card ≤ M * Fintype.card G

def AgreeOn (A : G → Finset G) (R C : G → G → G) : Prop :=
  ∀ a k, k ∈ A a → R a k = C k a

def offsetCount (M D : ℕ) : ℕ := 2*M*M^8*D^2 + 1

private theorem diff_signed {M : ℕ} (R : G → G → G) (hR : Lines M R) (a b : G) :
    SignedGraphSum 2 M (R a - R b) := by
  refine ⟨2, le_rfl, ![R a, R b], ![false,true], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hR a
    · exact hR b
  · simp [Fin.sum_univ_two, sub_eq_add_neg]

private theorem correction_at (A : G → Finset G) (R C : G → G → G)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (hR : Lines M R) (hC : Lines M C)
    (hag : AgreeOn A R C) (d : G) :
    ∃ (P : G → G → G → G) (K : G → Finset G),
      (∀ a k, P a a k = 0) ∧ (∀ k, (K k).card ≤ 2*M*D^2 + 1) ∧
      (∀ a b k, P a b k ∈ K k) ∧
      ∀ a b, a - b = d → Fintype.card G ≤ D * (A a ∩ A b).card →
        (univ.image (R a - R b - P a b)).card ≤ offsetCount M D := by
  let I := {z : G × G // z.1 - z.2 = d ∧ Fintype.card G ≤ D * (A z.1 ∩ A z.2).card}
  let F (z : I) := R z.val.1 - R z.val.2
  let U (z : I) := A z.val.1 ∩ A z.val.2
  have hm (k : G) : (activeHeights F U k).card ≤ M := by
    refine le_trans (card_le_card ?_) (difference_fiber _ (hC k) d)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_inter.mp (mem_filter.mp hz).2
    have he : z.val.2 + d = z.val.1 := (add_comm _ _).trans (sub_eq_iff_eq_add.mp z.property.1).symm
    exact mem_image.mpr ⟨z.val.2,mem_univ _,by
      simp only [F,Pi.sub_apply,hag _ _ h₁,hag _ _ h₂,he]⟩

  obtain ⟨T,ht,_,hcover⟩ := signed_sum_templates F U hD hM
    (fun z => diff_signed R hR z.val.1 z.val.2) (fun z => z.property.2) hm
  let K (k : G) := insert (0:G) (T.image (fun z => F z k))
  have choices (a b : G) : ∃ g : G → G, (a = b → ∀ k, g k = 0) ∧ (∀ k, g k ∈ K k) ∧
      (a-b = d → Fintype.card G ≤ D * (A a ∩ A b).card →
        (univ.image (R a - R b - g)).card ≤ offsetCount M D) := by
    by_cases hab : a = b
    · subst b
      refine ⟨0,fun _ _ => rfl,fun k => mem_insert_self _ _,fun _ _ => ?_⟩
      rw [sub_self, sub_zero]
      have hzero : (univ.image (0 : G → G)) ⊆ {(0:G)} := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := mem_image.mp hz
        exact mem_singleton_self _
      exact (card_le_card hzero).trans (by simp [offsetCount])
    by_cases hx : a-b = d ∧ Fintype.card G ≤ D * (A a ∩ A b).card
    · let z : I := ⟨(a,b),hx⟩
      obtain ⟨j,hj,hc⟩ := hcover z
      refine ⟨F j,fun h => (hab h).elim,fun k => ?_,fun _ _ => hc.trans (Nat.le_succ _)⟩
      exact mem_insert_of_mem (mem_image_of_mem _ hj)
    exact ⟨0,fun _ _ => rfl,fun _ => mem_insert_self _ _,fun h₁ h₂ => (hx ⟨h₁,h₂⟩).elim⟩
  choose P hP hk ho using choices
  exact ⟨P,K,fun a => hP a a rfl,fun k => (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans ht) 1),hk,ho⟩

theorem corrections (A : G → Finset G) (R C : G → G → G)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (hR : Lines M R) (hC : Lines M C)
    (hag : AgreeOn A R C) :
    ∃ (P : G → G → G → G) (K : G → G → Finset G),
      (∀ a k, P a a k = 0) ∧ (∀ d k, (K d k).card ≤ 2*M*D^2 + 1) ∧
      (∀ a b k, P a b k ∈ K (a-b) k) ∧
      ∀ a b, Fintype.card G ≤ D * (A a ∩ A b).card →
        (univ.image (R a - R b - P a b)).card ≤ offsetCount M D := by
  choose P K hp hc hk ho using correction_at A R C hM hD hR hC hag
  exact ⟨fun a b => P (a-b) a b,K,fun a => hp _ a,hc,fun a b => hk _ a b,
    fun a b => ho _ a b rfl⟩

end Green9
