import Green9.APFit
import Green9.JointSpectrum

/-!
# The Fourier cover on a zero-based block

Transfer the cyclic tail estimate to the actual block before subdivision.
The estimate only needs that the block occupies a quarter of the group.
-/
namespace Green9
open Finset
open scoped BigOperators
variable {p l H L : ℕ} [NeZero p] {ι : Type} [Fintype ι]

theorem sum_on_range (f : ZMod p → ℝ) (hl : l ≤ p) :
    (∑ x, indicator p (range l) x * f x) = ∑ t ∈ range l, f t := by
  simp only [indicator,ite_mul,one_mul,zero_mul,← sum_filter]
  refine sum_bij (fun x _ => x.val) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ h => ZMod.val_injective p h) ?_ ?_
  · intro t ht
    have hv : (t : ZMod p).val = t :=
      ZMod.val_natCast_of_lt ((mem_range.mp ht).trans_le hl)
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,hv.symm ▸ ht⟩,hv⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem range_discard (c : ZMod p → ℂ) {W η d : ℝ}
    (hw : ∑ r, ‖c r‖ ≤ W) (he : 0 < η) (hd : 0 ≤ d)
    (ht : 4*η*W ≤ d^2) (hl : l ≤ p) (hm : p ≤ 4*l) :
    ∑ t ∈ range l, ‖series (discard c η) (t:ZMod p)‖ ≤ d * l := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hmass : (𝔼 x, indicator p (range l) x) = (l:ℝ)/p := by
    have hh := sum_on_range (fun _ : ZMod p => (1:ℝ)) hl
    simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at hh
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,hh]
  have hq : (1/4:ℝ) ≤ (l:ℝ)/p := by
    rw [div_le_div_iff₀ (by norm_num) hp,one_mul,mul_comm]
    exact_mod_cast hm
  have h := discard_mean c (range l) hw he hd (by
    rw [hmass]
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (sq_nonneg d))
    linarith)
  rw [hmass,Fintype.expect_eq_sum_div_card,ZMod.card,
    sum_on_range (fun x => ‖series (discard c η) x‖) hl, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hp] at h
  exact h

theorem series_fit (c : ι → ZMod p → ℂ) {W η d : ℝ}
    (hw : ∀ i, ∑ r, ‖c i r‖ ≤ W) (he : 0 < η) (hd : 0 ≤ d)
    (ht : 4*η*W ≤ d^2) (hl : l ≤ p) (hm : p ≤ 4*l)
    (hL : 0 < L) (hH : 16*L ≤ H)
    (hs : H^⌈Fintype.card ι * (W / η)⌉₊ * L ≤ l) :
    APFit (range l) (fun i x => (series (c i) x).re) L (d + W*(32*(L:ℝ)/H)) := by
  let F := jointSpectrum c η
  let freq (k : Fin F.card) : ℕ := (F.equivFin.symm k).val.val
  have hc : F.card ≤ ⌈Fintype.card ι * (W / η)⌉₊ := by
    exact_mod_cast (joint_card c hw he).trans (Nat.le_ceil _)
  have hH' : 0 < H := by omega
  have hsize := (Nat.mul_le_mul_right L (Nat.pow_le_pow_right hH' hc)).trans hs
  obtain ⟨s,n,u,m,h₁,_,hcell,hcover,hf⟩ :=
    subdivideParent (a := 0) (q := 1) freq (by decide) (NeZero.pos p) hH' hL hsize
  rw [range_progression] at hcell hcover
  let w := 32*(L:ℝ)/H
  let b (i : ι) (k) := (series (retain (c i) η) (u k)).re
  refine ⟨Fin n,inferInstance,u,fun _ => 1*s,m,b,
    fun k => ⟨Nat.mul_pos (by decide) h₁,(hcell k).1,(hcell k).2.2⟩,hcover,?_⟩
  intro i
  let r (x : ℕ) := ‖series (discard (c i) η) x‖ + W*w
  calc
    _ ≤ ∑ k, ∑ x ∈ progression (u k) (1*s) (m k), r x := by
      refine sum_le_sum fun k _ => sum_le_sum fun x hx => ?_
      have hv (r) (hr' : r ∈ F) :
          ‖ZMod.stdAddChar ((x:ZMod p)*r) - ZMod.stdAddChar ((u k : ZMod p)*r)‖ ≤ w := by
        let j := F.equivFin ⟨r, hr'⟩
        have hh : freq j = r.val := by simp [freq,j]
        simpa only [hh,ZMod.natCast_zmod_val] using
          phase_variation hH' hH (hf k j x hx)
      have hvar := retain_variation c i x (u k) (hw i) (by unfold w; positivity : 0 ≤ w) hv
      unfold b r
      dsimp only
      rw [series_split (c i) η x, Complex.add_re, add_sub_assoc, ← Complex.sub_re]
      exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _)
        ((Complex.abs_re_le_norm _).trans hvar))
    _ = ∑ x ∈ range l, r x :=
      sum_over_partition _ (fun k => (hcell k).2.2) hcover r
    _ ≤ _ := by
      unfold r
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,add_mul,mul_comm (l:ℝ)]
      exact add_le_add (range_discard (c i) (hw i) he hd ht hl hm) le_rfl

end Green9
