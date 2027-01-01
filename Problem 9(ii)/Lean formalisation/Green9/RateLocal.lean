import Green9.RateLocalDefs
import Green9.RateLines
import Green9.APFourier
import Green9.APMap
import Green9.APGlue
import Green9.LineCombination
import Green9.APAverage
import Green9.APSample

/-!
# Effective common covers for mixtures of local forms

The threshold only uses the number of tests, the required length
and the error allowance. In particular it is uniform in the size
of the mixing set, the ambient cyclic group and the local side.
-/

namespace Green9
open Finset
open scoped BigOperators

theorem rate_lines_fit (M n K H L : ℕ) [NeZero (4*M)]
    (hM : 0 < M) (hL : 0 < L) (hH : 16*L ≤ H)
    (η d δ W : ℝ) (he : 0 < η) (hd : 0 ≤ d) (hδ : 0 < δ)
    (ht : 16*η*W ≤ d^2) :
    ∀ {p : ℕ} [NeZero p] {κ ι : Type} [Fintype κ] [Fintype ι],
      Fintype.card κ ≤ n →
      H^⌈Fintype.card ι * (4*W / η)⌉₊ * L ≤ M →
      ∀ (G c : κ → ZMod p → ℂ) (r : κ → ZMod p → ZMod p) (a : ι → κ → ℂ),
      (∀ i, ∑ j, ‖a i j‖ ≤ W) → (∀ j x, ‖G j x‖ ≤ 1) → (∀ j x, ‖c j x‖ ≤ 1) →
      (∀ j, (graphFourfold (r j)).card ≤ K*p) →
      ∀ l : ℕ, linesBound M n K δ ≤ l →
      APFit (range l) (fun i t => (∑ j, a i j * lineMean (G j) (c j) (r j) t).re)
        L (2*M*W*δ + (d + (4*W)*(32*(L:ℝ)/H))) := by
  intro p hp κ ι hκ hι hn hsize G c r a ha hg hc hgraph l hl
  obtain ⟨q,hq,hq',hf⟩ := rate_line_flattening K n M δ hδ hn r hgraph
  obtain ⟨k,u,m,hcell,hcover,_⟩ := step_partition (a := 0) (q := 1) (by decide)
    hq hM ((Nat.mul_le_mul_right M hq').trans hl)
  rw [range_progression] at hcell hcover
  refine APFit.glue (fun j => progression (u j) (1*q) (m j))
    (fun j => (hcell j).2.2) hcover ?_
  intro j
  rw [one_mul]
  apply APFit.map hq
  choose C hC herr using fun i => line_combination G c r (a i) W (ha i) hg hc q (u j)
    hM δ hδ.le (fun j b v hv => hf j b v hv.le)
  have hlo := (hcell j).1
  have hhi := (hcell j).2.1
  have htail : 4*η*(4*W) ≤ d^2 := by linarith
  have hfit := series_fit C hC he hd htail (by omega : m j ≤ 4*M)
    (by omega) hL hH (hsize.trans hlo)
  refine APFit.perturb hfit ?_
  intro i
  rw [mul_comm (2*(M:ℝ)*W*δ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht' => ?_
  have hlt : t < 2*M := (mem_range.mp ht').trans_le hhi
  have hh := (Complex.abs_re_le_norm _).trans (herr i t hlt)
  simpa only [Complex.sub_re,Nat.cast_add,Nat.cast_mul] using hh

theorem rate_local_fit_at (n L M H : ℕ) [NeZero (4*M)]
    (hM : 0 < M) (hL : 0 < L) (hH : 16*L ≤ H)
    (η σ α d δ : ℝ) (he : 0 < η) (he1 : η ≤ 1) (hs : 0 < σ)
    (ha : 0 < α) (hd : 0 ≤ d) (hδ : 0 < δ)
    (ht : 16*α*localMass η σ ≤ d^2)
    (hm : H^⌈(n:ℝ) * (4*localMass η σ / α)⌉₊ * L ≤ M) :
    ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ R l : ℕ, 0 < R → linesBound M (fitCount n η σ) (rankCost η σ) δ ≤ l → R ≤ 2*l → l ≤ R →
      ∀ T : ι → ℕ → ℝ, (∀ i, LocalForm R (T i)) →
      APFit (range l) T L
        (1024*(η+(modes η:ℝ)*σ) +
          (2*M*localMass η σ*δ + (d + (4*localMass η σ)*(32*(L:ℝ)/H)))) := by
  let k := n * (modes η * rankCount η σ)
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
  exact (rate_lines_fit M k (rankCost η σ) H L hM hL hH α d δ
    (localMass η σ) ha hd hδ ht hk hsize G c r a hw hg hc hr l hb).perturb (herr l hlo hhi)

theorem rate_local_fit (n L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ R l : ℕ, 0 < R → localBound n L ε ≤ l → R ≤ 2*l → l ≤ R →
      ∀ T : ι → ℕ → ℝ, (∀ i, LocalForm R (T i)) →
      APFit (range l) T L ε := by
  let η := ε/(8192+ε)
  have he : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have he' : η ≤ ε/8192 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (le_add_of_nonneg_right hε.le)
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
  intro ι hι hn R l hR hb hlo hhi T hT
  apply (rate_local_fit_at n L M H hM hL hH η σ α d δ he he1 hs ha hd.le hδ ht
    le_rfl hn R l hR hb hlo hhi T hT).mono
  change 1024*(η+(modes η:ℝ)*σ) + (2*M*W*δ + (d + (4*W)*(32*(L:ℝ)/H))) ≤ ε
  unfold d at hh hδ' ⊢
  linarith only [he',hs',hh,hδ']

theorem rate_mixture_fit (n L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∀ {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α], Fintype.card ι ≤ n →
      ∀ R l : ℕ, 0 < R → mixtureBound n L ε ≤ l → R ≤ 2*l → l ≤ R →
      ∀ T : ι → α → ℕ → ℝ, (∀ i j, LocalForm R (T i j)) →
      APFit (range l) (fun i t => 𝔼 b, T i b t) L ε := by
  let d := ε/2
  have hd : 0 < d := half_pos hε
  let k := ⌈5/d^2⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : 5/(k:ℝ) ≤ d^2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < d^2)).mp (Nat.le_ceil _)
  letI : NeZero k := ⟨hk.ne'⟩
  intro ι α hι hα hne hn R l hR hb hlo hhi T hT
  obtain ⟨z,hz⟩ := sample_local T hT hR (by omega : 0 < l) hk hd hk'
  have hc : Fintype.card (ι × Fin k) ≤ n*k := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  have h := rate_local_fit (n*k) L hL d hd hc R l hR hb hlo hhi (fun w => T w.1 (z w.1 w.2))
    (fun w => hT _ _)
  exact (h.average.perturb hz).mono (by unfold d; linarith)

end Green9
