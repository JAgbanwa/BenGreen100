import Green9.APLocal
import Green9.APSample

/-!
# A uniform cover for arbitrary finite averages of local forms

The threshold is chosen before the mixing set. Sampling before
extracting the lines prevents its cardinality from entering the step.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem mixture_fit (n L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α], Fintype.card ι ≤ n →
      ∀ R l : ℕ, 0 < R → B ≤ l → R ≤ 2*l → l ≤ R →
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
  obtain ⟨B,hB⟩ := local_fit (n*k) L hL d hd
  refine ⟨B,?_⟩
  intro ι α hι hα hne hn R l hR hb hlo hhi T hT
  obtain ⟨z,hz⟩ := sample_local T hT hR (by omega : 0 < l) hk hd hk'
  have hc : Fintype.card (ι × Fin k) ≤ n*k := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  have h := hB hc R l hR hb hlo hhi (fun w => T w.1 (z w.1 w.2))
    (fun w => hT _ _)
  exact (h.average.perturb hz).mono (by unfold d; linarith)

theorem frozen_mixture {p D s R K : ℕ} [NeZero p]
    (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (z : Fin K → ZMod p × ZMod p)
    (E : ℕ → ℕ → Finset (ZMod p × ZMod p)) (θ : Fin K → ℕ → ℕ → ZMod p)
    (x : ZMod p) (hf : ∀ i, |f i| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1) :
    ∃ V : Fin K × Fin D × Fin D → ℕ → ℝ, (∀ j, LocalForm R (V j)) ∧
      ∀ t, (𝔼 j, frozenBox f r c q D s R (z j) E (θ j) x t) = 𝔼 j, V j t := by
  choose U hu he using fun j => frozen_local_form f r c q D s R (z j) E (θ j) x hf hc
  refine ⟨fun w => U w.1 w.2.1 w.2.2,fun w => hu _ _ _,?_⟩
  intro t
  simp only [he,window]
  conv_rhs => rw [← univ_product_univ,expect_product]

end Green9
