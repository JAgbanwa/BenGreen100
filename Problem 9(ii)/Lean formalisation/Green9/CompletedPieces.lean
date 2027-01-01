import Green9.Completion
import Green9.Thinning
import Green9.Greedy

/-!
# Decomposing an arbitrary supported graph

Thin rows only after restricting to the current remainder. This makes the
size of a new piece independent of the requested number of holes.
-/
namespace Green9
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def Completed (M L : ℕ) (r : G → G → G) (U : Finset (G × G)) : Prop :=
  ∃ (A : G → Finset G) (R C : G → G → G), Lines M R ∧ Lines M C ∧
    AgreeOn A R C ∧ L * (∑ h, (univ \ A h).card) ≤ 10 * (Fintype.card G)^2 ∧
    ∀ h k, (h,k) ∈ U → k ∈ A h ∧ R h k = r h k

theorem completed_empty (M L : ℕ) (hm : 0 < M) (r : G → G → G) :
    Completed M L r ∅ := by
  have hz : Lines M (fun _ _ : G => 0) := fun _ =>
    zero_fourfold.trans (Nat.le_mul_of_pos_left _ hm)
  refine ⟨fun _ => univ,_,_,hz,hz,fun _ _ _ => rfl,?_,?_⟩ <;> simp

theorem completed_piece (r R C : G → G → G) (E : Finset (G × G)) (M B L : ℕ)
    (hm : 0 < M) (hb : 1 ≤ B) (hl : 128*(2*B)^2 ≤ L)
    (hR : Lines M R) (hC : Lines M C)
    (ha : ∀ a k, (a,k) ∈ E → R a k = r a k ∧ C k a = r a k)
    (hd : (Fintype.card G)^2 ≤ B * E.card) :
    ∃ U ⊆ E, Completed (completionCost M (2*B) L) L r U ∧
      (Fintype.card G)^2 ≤ (16*(2*B)^2)*U.card := by
  obtain ⟨A,hs,hmass,hrow⟩ := thin_rows E B hb hd
  have hag : AgreeOn A R C := by
    intro a k hk
    obtain ⟨h₁,h₂⟩ := ha a k (hs a k hk)
    exact h₁.trans h₂.symm
  obtain ⟨A',R',C',h₁,h₂,h₃,h₄,h₅⟩ :=
    complete_matrix A R C M (2*B) L hm (by omega) hl hmass hrow hR hC hag
  let V (a : G) := (A a ∩ A' a).filter (fun k => R' a k = R a k)
  let U := univ.filter (fun z : G × G => z.2 ∈ V z.1)
  have he : U.card = ∑ a, (V a).card := by
    rw [show U.card = ∑ z : G × G, if z.2 ∈ V z.1 then (1:ℕ) else 0 by
      simp only [U, sum_boole, Nat.cast_id], Fintype.sum_prod_type]
    simp
  refine ⟨U,?_,⟨A',R',C',h₁,h₂,h₃,h₄,?_⟩,by rw [he]; exact h₅⟩
  · intro z hz
    exact hs z.1 z.2 (mem_inter.mp (mem_filter.mp (mem_filter.mp hz).2).1).1
  · intro h k hk
    obtain ⟨ht,heq⟩ := mem_filter.mp (mem_filter.mp hk).2
    obtain ⟨ha',hb'⟩ := mem_inter.mp ht
    exact ⟨hb',heq.trans (ha h k (hs h k ha')).1⟩

/-- Repeated extraction. The exception set is at most 1/B of the square. -/
theorem completed_pieces (r R C : G → G → G) (V : Finset (G × G)) (M B L : ℕ)
    (hm : 0 < M) (hb : 1 ≤ B) (hl : 128*(2*B)^2 ≤ L)
    (hR : Lines M R) (hC : Lines M C)
    (ha : ∀ a k, (a,k) ∈ V → R a k = r a k ∧ C k a = r a k) :
    ∃ (U : Fin (16*(2*B)^2) → Finset (G × G)) (E : Finset (G × G)),
      (∀ i, Completed (completionCost M (2*B) L) L r (U i)) ∧
      (E.card : ℝ) ≤ (Fintype.card G : ℝ)^2 / B ∧
      ∀ z, (if z ∈ V then (1:ℝ) else 0) = (if z ∈ E then (1:ℝ) else 0) +
        ∑ i, if z ∈ U i then (1:ℝ) else 0 := by
  let m := 16*(2*B)^2
  have hm' : 0 < (m : ℝ) := by unfold m; positivity
  have hb' : 0 < (B : ℝ) := by positivity
  have hv : (V.card : ℝ) ≤ (m : ℝ) * ((Fintype.card G : ℝ)^2 / m) := by
    rw [mul_div_cancel₀ _ hm'.ne']
    have hv := card_le_univ V
    rw [Fintype.card_prod, ← sq] at hv
    exact_mod_cast hv
  refine greedy_pieces V _ (completed_empty _ L (completionCost_pos hm) r) _ _
    (by positivity) m hv ?_
  intro E he he'
  have hd : (Fintype.card G)^2 ≤ B * E.card := by
    have hh := ((div_lt_iff₀ hb').mp he').le
    rw [mul_comm] at hh
    exact_mod_cast hh
  obtain ⟨U,hu,hc,hn⟩ := completed_piece r R C E M B L hm hb hl hR hC
    (fun a k h => ha a k (he h)) hd
  refine ⟨U, hu, hc, (div_le_iff₀ hm').mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hn

end Green9
