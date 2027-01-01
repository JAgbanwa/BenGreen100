import Green9.Corrections
import Green9.PatchBound

/-!
# Patching one orientation of a partial matrix

Extended rows and columns are kept as two total functions. On the
covered set they agree. Off that set they may take different values.
This avoids introducing a density condition on any intermediate line.
-/
namespace Green9
noncomputable section
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def patchCost (M D n : ℕ) : ℕ :=
  (n * offsetCount M D + 1)^4 * M + (n * (n * (n * (2*M*D^2+1)) + 1))^4 * M

theorem patchCost_pos {M D n : ℕ} (hm : 0 < M) : 0 < patchCost M D n := by
  unfold patchCost
  positivity

private lemma union_bound {α β : Type} [DecidableEq β]
    (T : Finset α) (W : α → Finset β) {m : ℕ}
    (h : ∀ i ∈ T, (W i).card ≤ m) : (T.biUnion W).card ≤ T.card * m := by
  refine card_biUnion_le.trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, smul_eq_mul]

theorem patch (A : G → Finset G) (R C : G → G → G) (H T : Finset G)
    (b : G → G) (U : G → Finset G) {M D n : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hR : Lines M R) (hC : Lines M C) (hag : AgreeOn A R C)
    (hz : 0 ∈ T) (ht : T.card ≤ n)
    (hb : ∀ h ∈ H, b h = h) (hbt : ∀ h, b h - h ∈ T)
    (hu : ∀ h k, k ∈ U h → ∃ t ∈ T, k ∈ A (h+t) ∧
      Fintype.card G ≤ D * (A (h+t) ∩ A (b h)).card) :
    ∃ (B : G → Finset G) (R' C' : G → G → G),
      Lines (patchCost M D n) R' ∧ Lines (patchCost M D n) C' ∧ AgreeOn B R' C' ∧
      (∀ h, U h ⊆ B h) ∧ (∀ h ∈ H, ∀ k ∈ A h, k ∈ B h ∧ R' h k = R h k) := by
  obtain ⟨P,K,_,hk,hp,ho⟩ := corrections A R C hM hD hR hC hag
  let B (h) := U h ∪ if h ∈ H then A h else ∅
  let good (h) := T.filter fun t => Fintype.card G ≤ D * (A (h+t) ∩ A (b h)).card
  let V (h) := insert (0:G) ((good h).biUnion fun t =>
    univ.image (R (h+t) - R (b h) - P (h+t) (b h)))
  let W (k) := insert (0:G) (T.biUnion fun t =>
    T.biUnion fun u => (K (t-u) k).image (fun z => -z))
  have hv (h) : (V h).card ≤ n * offsetCount M D + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    have hgood : (good h).card ≤ n := (card_le_card (filter_subset _ _)).trans ht
    exact (union_bound _ _ (fun t hmem => ho (h+t) (b h) (mem_filter.mp hmem).2)).trans
      (Nat.mul_le_mul_right _ hgood)
  have hw (k) : (W k).card ≤ n * (n * (2*M*D^2+1)) + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine le_trans (union_bound _ _ ?_) (Nat.mul_le_mul_right _ ht)
    intro t _
    refine le_trans (union_bound _ _ ?_) (Nat.mul_le_mul_right _ ht)
    exact fun u _ => card_image_le.trans (hk (t-u) k)

  have choices (h k : G) : ∃ y : G, k ∈ B h →
      y - R (b h) k ∈ V h ∧ (∃ t ∈ T, y - C k (h+t) ∈ W k) ∧
        (h ∈ H → k ∈ A h → y = R h k) := by
    by_cases hold : h ∈ H ∧ k ∈ A h
    · refine ⟨R h k, fun _ => ⟨?_,⟨0,hz,?_⟩,fun _ _ => rfl⟩⟩
      · rw [hb h hold.1, sub_self]
        exact mem_insert_self _ _
      · rw [add_zero,hag h k hold.2,sub_self]
        exact mem_insert_self _ _
    by_cases hu' : k ∈ U h
    · obtain ⟨t,htt,hat,hov⟩ := hu h k hu'
      refine ⟨R (h+t) k - P (h+t) (b h) k,fun _ => ⟨?_,⟨t,htt,?_⟩,
        fun hh ha => (hold ⟨hh,ha⟩).elim⟩⟩
      · apply mem_insert_of_mem
        apply mem_biUnion.mpr
        exact ⟨t,mem_filter.mpr ⟨htt,hov⟩,mem_image.mpr
          ⟨k,mem_univ _,by simp only [Pi.sub_apply]; abel⟩⟩
      · apply mem_insert_of_mem
        apply mem_biUnion.mpr
        refine ⟨t,htt,mem_biUnion.mpr ⟨b h - h,hbt h,?_⟩⟩
        have he : t - (b h - h) = h+t - b h := by abel
        rw [he, ← hag _ _ hat]
        exact mem_image.mpr ⟨_,hp (h+t) (b h) k,by abel⟩
    refine ⟨0,fun hmem => ?_⟩
    have hh := (mem_union.mp hmem).resolve_left hu'
    by_cases hH : h ∈ H
    · rw [if_pos hH] at hh
      exact (hold ⟨hH,hh⟩).elim
    · rw [if_neg hH] at hh
      simp at hh
  choose y hy using choices
  let R' (h k : G) := if k ∈ B h then y h k else R (b h) k
  let C' (k h : G) := if k ∈ B h then y h k else C k h
  refine ⟨B,R',C',?_,?_,?_,fun _ => subset_union_left,?_⟩
  · intro h
    have hv' (k) : R' h k - R (b h) k ∈ V h := by
      by_cases hmem : k ∈ B h
      · simpa only [R',if_pos hmem] using (hy h k hmem).1
      · simp [R',hmem,V]
    have hbound := patch_bound _ (R' h) {0} (V h) (hR (b h)) (fun k =>
      ⟨0,mem_singleton_self _,_,hv' k,by rw [add_zero]; abel⟩)
    rw [card_singleton,one_mul] at hbound
    refine hbound.trans (Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_add_right _ _)))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hv h) _)
  · intro k
    have hw' (h) : ∃ t ∈ T, C' k h - C k (h+t) ∈ W k := by
      by_cases hmem : k ∈ B h
      · simpa only [C',if_pos hmem] using (hy h k hmem).2.1
      · exact ⟨0,hz,by simp [C',hmem,W]⟩
    have hbound := patch_bound _ (C' k) T (W k) (hC k) (fun h => by
      obtain ⟨t,htt,hwt⟩ := hw' h
      exact ⟨t,htt,_,hwt,by abel⟩)
    refine hbound.trans (Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_add_left _ _)))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul ht (hw k)) _)
  · intro a k hk'
    simp [C',R',hk']
  · intro h hh k hk'
    have hmem : k ∈ B h := mem_union_right _ (by rw [if_pos hh]; exact hk')
    exact ⟨hmem,by rw [show R' h k = y h k from if_pos hmem]; exact (hy h k hmem).2.2 hh hk'⟩

end
end Green9
