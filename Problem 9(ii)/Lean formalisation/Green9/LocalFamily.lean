import Green9.LocalLines

/-!
# One index set for the local forms on a block

Use the test index as the first coordinate of the common line family.
Only the lines extracted from the test being approximated receive a
nonzero coefficient, so the mass bound is independent of the list size.
-/
namespace Green9
open Finset
open scoped BigOperators
noncomputable section

abbrev LocalIndex (ι : Type) (η σ : ℝ) :=
  ι × Fin (modes η) × Fin (rankCount η σ)

def localMass (η σ : ℝ) : ℝ := 64 * (modes η : ℝ) * (rankCount η σ : ℝ)

theorem local_family {ι : Type} [Fintype ι] (M : ℕ) [NeZero (8*M)] (hM : 0 < M)
    (T : ι → ℕ → ℝ) (ht : ∀ i, LocalForm M (T i)) {η σ : ℝ}
    (he : 0 < η) (he1 : η ≤ 1) (hs : 0 < σ) :
    ∃ (G c : LocalIndex ι η σ → ZMod (8*M) → ℂ)
      (r : LocalIndex ι η σ → ZMod (8*M) → ZMod (8*M))
      (a : ι → LocalIndex ι η σ → ℂ),
      (∀ i, ∑ j, ‖a i j‖ ≤ localMass η σ) ∧
      (∀ j x, ‖G j x‖ ≤ 1) ∧ (∀ j x, ‖c j x‖ ≤ 1) ∧
      (∀ j, (graphFourfold (r j)).card ≤ rankCost η σ * (8*M)) ∧
      ∀ l : ℕ, M ≤ 2*l → l ≤ M → ∀ i,
        ∑ x ∈ range l, |T i x - (∑ j, a i j * lineMean (G j) (c j) (r j) x).re| ≤
          1024 * (η + (modes η : ℝ)*σ) * (range l).card := by
  classical
  choose G r c hG hr hc herr using fun i => local_lines M hM (T i) (ht i) he he1 hs
  let a (i : ι) (j : LocalIndex ι η σ) : ℂ := if j.1 = i then 64 else 0
  refine ⟨fun j => G j.1,fun j => c j.1 j.2,fun j => r j.1 j.2,a,?_,
    fun j => hG j.1,fun j => hc j.1 j.2,fun j => hr j.1 j.2,?_⟩
  · intro i
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i)]
    · simp only [a,if_true,Complex.norm_ofNat,sum_const,card_univ,
        Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,localMass]
      exact le_of_eq (by ring)
    · intro j _ hji
      simp [a,hji]
  intro l hlo hhi i
  have heq (x : ℕ) :
      (∑ j : LocalIndex ι η σ, a i j *
        lineMean (G j.1) (c j.1 j.2) (r j.1 j.2) x).re =
        64 * (∑ j, lineMean (G i) (c i j) (r i j) x).re := by
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i)]
    · simp only [a,if_true,← mul_sum]
      norm_num [Complex.mul_re]
    · intro j _ hji
      simp [a,hji]
  have hl : 0 < l := by omega
  have h := herr i l hlo hhi
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (by positivity)] at h
  simp only [heq,card_range]
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

end
end Green9
