import Green9.APFit

/-!
# Transporting a common progression partition to cyclic cells

When N lies below the modulus, summing over a cell of the cyclic
group is the same as summing over its ordinary natural representatives.
Reindex the partition by a single finite ordinal for all tests.
-/

namespace Green9
open Finset
open scoped BigOperators

variable {ι : Type} {N p L : ℕ} [NeZero p] {P : Finset ℕ}
    {T : ι → ZMod p → ℝ} {D ε : ℝ}

theorem sum_indicator_mul_natCast (hP : P ⊆ Icc 1 N) (hp : N < p) (f : ZMod p → ℝ) :
    ∑ x, indicator p P x * f x = ∑ n ∈ P, f (n:ZMod p) := by
  simp only [indicator, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · exact fun _ hx => (mem_filter.mp hx).2
  · exact fun _ _ _ _ heq => ZMod.val_injective p heq
  · intro n hn
    have hlt : n < p := ((mem_Icc.mp (hP hn)).2).trans_lt hp
    have hv : (n : ZMod p).val = n := ZMod.val_natCast_of_lt hlt
    exact ⟨(n:ZMod p),mem_filter.mpr ⟨mem_univ _,hv.symm ▸ hn⟩,hv⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem APFit.cells (h : APFit P (fun i x => T i (x:ZMod p)) L ε)
    (hP : P ⊆ Icc 1 N) (hp : N < p) (hL : 0 < L)
    (hr : Real.log (2 * (N : ℝ)) / Real.log (2 * (L : ℝ)) ≤ D) :
    ∃ (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : ι → Fin n → ℝ),
      (∀ k, GoodCell N p D (v k)) ∧ (∀ x, ∑ k, v k x = indicator p P x) ∧
      ∀ i, oscillation v (b i) (T i) 1 ≤ ε * (𝔼 x, indicator p P x) := by
  obtain ⟨κ,hκ,u,d,l,b,hs,hcover,herr⟩ := h
  let Q (j : κ) := progression (u j) (d j) (l j)
  let v (j : κ) := indicator p (Q j)
  have hsub (j : κ) : Q j ⊆ Icc 1 N := (hs j).2.2.trans hP
  have hgood (j : κ) : GoodCell N p D (v j) := by
    have hl : 1 ≤ l j := hL.trans_le (hs j).2.1
    left
    refine ⟨u j,d j,l j,(hs j).1,hl,hsub j,?_,1,zero_le_one,?_⟩
    · have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
      have hpos := Real.log_pos (by linarith : 1 < 2 * (L:ℝ))
      have hle : Real.log (2*(L:ℝ)) ≤ Real.log (2*(l j:ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 (hs j).2.1)
      have hu : u j ∈ Q j :=
        mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,hl⟩,by simp⟩
      have hn : (1:ℝ) ≤ N := by
        have hN := mem_Icc.mp (hsub j hu)
        exact_mod_cast hN.1.trans hN.2
      exact (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hpos hle).trans hr
    · funext x
      exact (one_mul _).symm
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun k => v (e k), fun i k => b i (e k), fun k => hgood (e k),?_,?_⟩
  · intro x
    rw [Equiv.sum_comp e (fun j => v j x)]
    by_cases hx : x.val ∈ P
    · obtain ⟨i,hi,hu⟩ := hcover x.val hx
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp only [v,Q,indicator,if_pos hi,if_pos hx]
      · intro j _ hji
        exact if_neg (fun hj => hji (hu j hj))
    · rw [show indicator p P x = 0 from if_neg hx]
      exact sum_eq_zero fun j _ => if_neg (fun hj => hx ((hs j).2.2 hj))
  · intro i
    unfold oscillation
    simp only [Pi.one_apply,mul_one,Fintype.expect_eq_sum_div_card,ZMod.card]
    rw [sum_indicator hp hP, ← mul_div_assoc]
    simp only [div_eq_mul_inv, ← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcell (j : κ) : ∑ x, v j x * |T i x - b i j| =
        ∑ y ∈ Q j, |T i (y:ZMod p) - b i j| :=
      sum_indicator_mul_natCast (hsub j) hp (fun x => |T i x - b i j|)
    simp only [hcell]
    rw [Equiv.sum_comp e (fun j => ∑ y ∈ Q j, |T i (y:ZMod p) - b i j|)]
    exact herr i

end Green9
