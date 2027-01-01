import Green9.JointSpectrum
import Green9.LineSeries
import Green9.TruncateSlice
import Green9.StepPartition

/-!
# Common exact covers for families of Fourier series

The progression length is an input. An explicit size inequality guarantees
that all large frequencies can be treated on this single partition. The
residual energy is charged on the parent, independently of the child count.
-/
namespace Green9
noncomputable section
open Finset
open scoped BigOperators
variable {N p a q l H L : ℕ} [NeZero p] {ι : Type} [Fintype ι]

theorem series_cover (c : ι → ZMod p → ℂ) {W η d D : ℝ}
    (hw : ∀ i, ∑ r, ‖c i r‖ ≤ W) (he : 0 < η) (hd : 0 ≤ d)
    (ht : η*W ≤ d^2 * (𝔼 x, indicator p (progression a q l) x))
    (hP : progression a q l ⊆ Icc 1 N) (hq : 0 < q)
    (hl : 0 < L) (hH : 16*L ≤ H)
    (hs : H^⌈Fintype.card ι * (W / η)⌉₊ * L ≤ l)
    (hr : Real.log (2 * (N:ℝ)) / Real.log (2 * (L:ℝ)) ≤ D) :
    ∃ (n : ℕ) (v : Fin n → ZMod p → ℝ) (b : ι → Fin n → ℝ),
      (∀ k, GoodCell N p D (v k)) ∧ (∀ x, ∑ k, v k x = indicator p (progression a q l) x) ∧
      ∀ i, oscillation v (b i) (fun x => (series (c i) x).re) 1 ≤
        (d + W*(32*(L:ℝ)/H)) * (𝔼 x, indicator p (progression a q l) x) := by
  let F := jointSpectrum c η
  let freq (k : Fin F.card) : ℕ := (F.equivFin.symm k).val.val
  have hc : F.card ≤ ⌈Fintype.card ι * (W / η)⌉₊ := by
    exact_mod_cast (joint_card c hw he).trans (Nat.le_ceil _)
  have hH' : 0 < H := by omega
  have hsize := (Nat.mul_le_mul_right L (Nat.pow_le_pow_right hH' hc)).trans hs
  obtain ⟨s,n,u,m,h₁,_,hcell,hcover,hf⟩ :=
    subdivideParent (a := a) freq hq (NeZero.pos p) hH' hl hsize
  let w := 32*(L:ℝ)/H
  let b (i : ι) (k) := (series (retain (c i) η) (u k)).re
  let r (i : ι) (x : ZMod p) := ‖series (discard (c i) η) x‖ + W*w
  refine cover_of_partition_error (ts := fun i x => (series (c i) x).re)
    u (fun _ => q*s) m b r hP (fun _ => Nat.mul_pos hq h₁)
    (fun k => hl.trans_le (hcell k).1) (fun k => (hcell k).2.2) ?_ hcover ?_ ?_
  · intro k
    have hh : (1:ℝ) ≤ L := by exact_mod_cast hl
    have hpos := Real.log_pos (by linarith : 1 < 2 * (L:ℝ))
    have hle : Real.log (2*(L:ℝ)) ≤ Real.log (2*(m k:ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 (hcell k).1)
    have hN : 1 ≤ N := by
      have hu : u k ∈ progression (u k) (q*s) (m k) :=
        mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,hl.trans_le (hcell k).1⟩,by simp⟩
      exact (mem_Icc.mp (hP ((hcell k).2.2 hu))).1.trans (mem_Icc.mp (hP ((hcell k).2.2 hu))).2
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hpos hle).trans hr
  · intro i k x hx
    have hv (r) (hr' : r ∈ F) :
        ‖ZMod.stdAddChar (x*r) - ZMod.stdAddChar ((u k : ZMod p)*r)‖ ≤ w := by
      let j := F.equivFin ⟨r, hr'⟩
      have hh : freq j = r.val := by simp [freq,j]
      simpa only [hh,ZMod.natCast_zmod_val] using
        phase_variation hH' hH (hf k j x.val hx)
    have hvar := retain_variation c i x (u k) (hw i) (by unfold w; positivity : 0 ≤ w) hv
    unfold b r
    dsimp only
    rw [series_split (c i) η x, Complex.add_re, add_sub_assoc, ← Complex.sub_re]
    exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _)
      ((Complex.abs_re_le_norm _).trans hvar))
  · intro i
    unfold r
    simp only [mul_add,expect_add_distrib,← expect_mul]
    rw [add_mul, mul_comm (W*(32*(L:ℝ)/H))]
    exact add_le_add (discard_mean (c i) _ (hw i) he hd ht) le_rfl

end
end Green9
