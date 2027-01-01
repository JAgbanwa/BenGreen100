import Green9.ParentEnergy

/-!
# Mass of a padded block

On the auxiliary cyclic group of order 4M a block of length at least
M carries at least a quarter of the normalized counting measure.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem block_image (l : ℕ) : progression 1 1 l = Icc 1 l := by
  ext x
  simp only [progression,mem_image,mem_Icc,Nat.mul_one]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · intro hx
    exact ⟨x,hx,by omega⟩

theorem block_mass (M l : ℕ) [NeZero (4*M)] (hM : 0 < M) (hlo : M ≤ l)
    (hhi : l < 2*M) :
    progression 1 1 l ⊆ Icc 1 (4*M) ∧
    (∀ x : ℕ, x ∈ progression 1 1 l → x < 2*M) ∧
    (1/4 : ℝ) ≤ (𝔼 x, indicator (4*M) (progression 1 1 l) x) := by
  have hs : progression 1 1 l ⊆ Icc 1 l := (block_image l).le
  refine ⟨hs.trans (Icc_subset_Icc le_rfl (by omega)),
    fun x hx => ((mem_Icc.mp (hs hx)).2).trans_lt hhi,?_⟩
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,sum_indicator (by omega : l < 4*M) hs,
    progression_card (by decide),Nat.cast_mul,Nat.cast_ofNat]
  apply (le_div_iff₀ (by positivity)).mpr
  have h : (M : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlo
  linarith

end Green9
