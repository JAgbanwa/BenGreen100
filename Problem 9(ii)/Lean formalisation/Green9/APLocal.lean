import Green9.APLines
import Green9.LocalFamily
import Green9.APAverage

/-!
# Exact simultaneous covers of the original three-input expressions

The size threshold is uniform in the functions and their shifts. It is
chosen before the side R or interval length l is known. No recurrence
or regularity hypothesis occurs in the result.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem local_fit_at (n L M H : ℕ) [NeZero (4*M)]
    (hM : 0 < M) (hL : 0 < L) (hH : 16*L ≤ H)
    (η σ α d δ : ℝ) (he : 0 < η) (he1 : η ≤ 1) (hs : 0 < σ)
    (ha : 0 < α) (hd : 0 ≤ d) (hδ : 0 < δ)
    (ht : 16*α*localMass η σ ≤ d^2)
    (hm : H^⌈(n:ℝ) * (4*localMass η σ / α)⌉₊ * L ≤ M) :
    ∃ B : ℕ, ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ R l : ℕ, 0 < R → B ≤ l → R ≤ 2*l → l ≤ R →
      ∀ T : ι → ℕ → ℝ, (∀ i, LocalForm R (T i)) →
      APFit (range l) T L
        (1024*(η+(modes η:ℝ)*σ) +
          (2*M*localMass η σ*δ + (d + (4*localMass η σ)*(32*(L:ℝ)/H)))) := by
  let k := n * (modes η * rankCount η σ)
  obtain ⟨B,hB⟩ := lines_fit M k (rankCost η σ) H L hM hL hH α d δ
    (localMass η σ) ha hd hδ ht
  refine ⟨B,?_⟩
  intro ι hι hn R l hR hb hlo hhi T hT
  letI : NeZero (8*R) := ⟨by positivity⟩
  obtain ⟨G,c,r,a,hw,hg,hc,hr,herr⟩ := local_family R hR T hT he he1 hs
  have hk : Fintype.card (LocalIndex ι η σ) ≤ k := by
    simp only [LocalIndex,Fintype.card_prod,Fintype.card_fin,k]
    exact Nat.mul_le_mul_right _ hn
  have hsize : H^⌈(Fintype.card ι : ℝ) * (4*localMass η σ / α)⌉₊ * L ≤ M := by
    apply le_trans _ hm
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by omega : 0 < H)
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by unfold localMass; positivity)
  exact (hB hk hsize G c r a hw hg hc hr l hb).perturb (herr l hlo hhi)

theorem local_fit (n L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ R l : ℕ, 0 < R → B ≤ l → R ≤ 2*l → l ≤ R →
      ∀ T : ι → ℕ → ℝ, (∀ i, LocalForm R (T i)) →
      APFit (range l) T L ε := by
  let η := min 1 (ε/8192)
  have he : 0 < η := lt_min (by norm_num) (by positivity)
  have he1 : η ≤ 1 := min_le_left _ _
  have he' : η ≤ ε/8192 := min_le_right _ _
  let σ := ε/8192 / ((modes η:ℝ)+1)
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : (modes η:ℝ)*σ ≤ ε/8192 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hs.le)
    exact (mul_div_cancel₀ _ (by positivity : (modes η:ℝ)+1 ≠ 0)).le
  let W := localMass η σ
  have hw : 0 ≤ W := by unfold W localMass; positivity
  let d := ε/4
  have hd : 0 < d := by unfold d; positivity
  let α := d^2 / (16*(W+1))
  have ha : 0 < α := by unfold α; positivity
  have ht : 16*α*W ≤ d^2 := by
    have hh : α*(16*(W+1)) = d^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,ha]
  let H := 16*L + ⌈(4*W*(32*(L:ℝ)))/d⌉₊
  have hH : 16*L ≤ H := Nat.le_add_right _ _
  have hhp : 0 < H := by omega
  have hh : (4*W)*(32*(L:ℝ)/H) ≤ d := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < H),mul_comm d]
    exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_add_left _ _)))
  let M := H^⌈(n:ℝ) * (4*W / α)⌉₊ * L
  have hM : 0 < M := by unfold M; positivity
  letI : NeZero (4*M) := ⟨by positivity⟩
  let δ := d / (2*M*W+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 2*M*W*δ ≤ d := by
    have h : δ*(2*M*W+1) = d := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h,hδ]
  obtain ⟨B,hB⟩ := local_fit_at n L M H hM hL hH η σ α d δ he he1 hs ha hd.le hδ ht le_rfl
  refine ⟨B,?_⟩
  intro ι hι hn R l hR hb hlo hhi T hT
  apply (hB hn R l hR hb hlo hhi T hT).mono
  change 1024*(η+(modes η:ℝ)*σ) + (2*M*W*δ + (d + (4*W)*(32*(L:ℝ)/H))) ≤ ε
  unfold d at hh hδ' ⊢
  linarith only [he',hs',hh,hδ']

end Green9
