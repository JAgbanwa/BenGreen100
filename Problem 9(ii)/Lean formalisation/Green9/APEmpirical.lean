import Green9.LocalForm

/-!
# From a joint empirical estimate to each test on the parent interval

Each squared error is nonnegative, so discarding the other tests only
costs the number of tests. Cauchy–Schwarz then gives the required sum
of absolute errors, counted once on the parent.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem empirical_range {ι : Type} [Fintype ι] [Nonempty ι] {l : ℕ} (hl : 0 < l)
    (U V : ι → ℕ → ℝ) {a δ : ℝ} (hd : 0 < δ)
    (h : (𝔼 w : ι × Fin l, (U w.1 w.2.val - V w.1 w.2.val)^2) ≤ a)
    (ha : (Fintype.card ι : ℝ)*a ≤ δ^2) :
    ∀ i, ∑ x ∈ range l, |V i x - U i x| ≤ δ * (range l).card := by
  letI : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  let E (i : ι) (j : Fin l) := U i j.val - V i j.val
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he : ∑ i, (𝔼 j, (E i j)^2) ≤ δ^2 := by
    rw [← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,
      div_le_iff₀ hp,mul_comm a] at h
    exact h.trans ha
  intro i
  have he' : (𝔼 j, (E i j)^2) ≤ δ^2 :=
    (single_le_sum (f := fun z => 𝔼 j, (E z j)^2)
      (fun z _ => expect_nonneg fun j _ => sq_nonneg _) (mem_univ i)).trans he
  have hm : (𝔼 j, |E i j|) ≤ δ := by
    apply le_of_sq_le_sq _ hd.le
    have hc := expect_mul_sq_le_sq_mul_sq univ (fun _ : Fin l => (1:ℝ)) (fun j => |E i j|)
    simp only [one_mul,one_pow,Fintype.expect_const,sq_abs] at hc
    exact hc.trans he'
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (by positivity)] at hm
  rw [card_range,← Fin.sum_univ_eq_sum_range]
  simpa only [E,abs_sub_comm] using hm

end Green9
