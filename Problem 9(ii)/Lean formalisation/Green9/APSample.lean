import Green9.LocalForm
import Green9.APFit

/-!
# Sampling a finite mixture of local forms

On a fixed block each test can choose its own sample. Only the number
of sampled forms, and hence the number of frequencies to be pooled,
needs a common bound.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem LocalForm.bound {R : ℕ} {T : ℕ → ℝ} (h : LocalForm R T) (hR : 0 < R)
    (x : ℕ) : |T x| ≤ 1 := by
  obtain ⟨F,G,H,c,hF,hG,hH,hc,he⟩ := h
  haveI : Nonempty (Fin R) := ⟨⟨0,hR⟩⟩
  rw [he,window]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  apply (Complex.abs_re_le_norm _).trans
  simp only [norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (hF _) (by positivity)
    (mul_le_one₀ (hG _) (norm_nonneg _) (hH _))) (norm_nonneg _) (hc _ _)

theorem sample_local {ι α : Type} [Fintype α] [Nonempty α] {R l k : ℕ}
    (T : ι → α → ℕ → ℝ) (ht : ∀ i j, LocalForm R (T i j))
    (hR : 0 < R) (hl : 0 < l) (hk : 0 < k) {δ : ℝ} (hd : 0 < δ)
    (hk' : 5/(k:ℝ) ≤ δ^2) :
    ∃ z : ι → Fin k → α, ∀ i, ∑ x ∈ range l,
      |(𝔼 b, T i b x) - (𝔼 j, T i (z i j) x)| ≤ δ * (range l).card := by
  haveI : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  choose z _hmark he using fun i =>
    empirical (fun a (x : Fin l) => T i a x.val) (fun _ => 0) hd
      (fun a x => (ht i a).bound hR x.val) (fun _ => le_rfl)
      (by simpa only [Fintype.expect_const] using hd.le) k hk
  refine ⟨z,?_⟩
  intro i
  let f (x : Fin l) := (𝔼 b, T i b x.val) - (𝔼 j, T i (z i j) x.val)
  have hc : (𝔼 x, |f x|)^2 ≤ 𝔼 x, (f x)^2 := by
    simpa only [one_mul, one_pow, Fintype.expect_const, sq_abs] using
      expect_mul_sq_le_sq_mul_sq univ (fun _ : Fin l => (1:ℝ)) (fun x => |f x|)
  have he' : (𝔼 x, (f x)^2) ≤ 5/(k:ℝ) := by
    apply le_trans _ (he i)
    exact expect_le_expect fun x _ => le_of_eq (sub_sq_comm _ _)
  have hsq := hc.trans (he'.trans hk')
  have hmean : (𝔼 x, |f x|) ≤ δ := by nlinarith only [hsq,hd]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (by positivity)] at hmean
  rw [card_range,← Fin.sum_univ_eq_sum_range]
  exact hmean

end Green9
