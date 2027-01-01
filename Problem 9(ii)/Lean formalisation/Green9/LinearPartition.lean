import Green9.Phase
import Green9.ProgressionPartition
import Green9.Budgets

/-!
# Partitions for tests controlled by linear frequencies

A common list of cyclic characters controlling all tests yields a split
of any admissible parent progression. Each child's constants are the
values of the tests at its first point.
-/

namespace Green9

/-- Turn pointwise variation control by a family of frequencies into an
exact partition with the required logarithmic length and error bounds. -/
theorem split_of_frequency_control {N p a q l e m : ℕ} [NeZero p] {S : ℝ}
    (he : 1000 ≤ e) (hS : 128 ≤ S) (hl : 1 ≤ l)
    (hN : S^(2*e) ≤ Real.log (2 * (N : ℝ)))
    (hr : Real.log (2 * (N : ℝ)) / Real.log (2 * (l : ℝ)) ≤ S^e)
    (hq : 0 < q) (hP : progression a q l ⊆ Finset.Icc 1 N)
    (ts : Fin m → ZMod p → ℝ) (F : Finset (ZMod p)) (hm : (F.card : ℝ) ≤ S^620)
    (hvar : ∀ j (x y : ZMod p),
      (∀ r ∈ F, ‖ZMod.stdAddChar (x*r) - ZMod.stdAddChar (y*r)‖ ≤ fineTol S / 4) →
      |ts j x - ts j y| ≤ fineTol S) :
    Split N (S^(2*e)) S ts (indicator p (progression a q l)) := by
  obtain ⟨L, H, hL, hH, hsize, hprec, hratio⟩ :=
    local_lengths_general he hS hl hN hr hm
  let freq (k : Fin F.card) : ℕ := (F.equivFin.symm k).val.val
  obtain ⟨s, n, u, d, hs, _, hcells, hcover, hfreq⟩ :=
    subdivideParent (a := a) freq hq (NeZero.pos p) hH hL hsize
  have hLL : 16 * L ≤ H := by
    have hu := hprec.trans (mul_le_of_le_one_left (by positivity) (fineTol_upper hS))
    have hu' : 128 * L ≤ H := by exact_mod_cast hu
    omega
  have hphase : 32 * (L : ℝ) / H ≤ fineTol S / 4 := by
    apply (div_le_iff₀ (by exact_mod_cast hH : (0 : ℝ) < H)).mpr
    linarith only [hprec]
  refine split_of_partition u (fun _ => q*s) d (fun j i => ts j (u i)) hP
    (fun _ => Nat.mul_pos hq hs) (fun i => hL.trans_le (hcells i).1)
    (fun i => (hcells i).2.2) ?_ hcover ?_
  · intro i
    have hpos : 0 < Real.log (2 * (L : ℝ)) := by
      have hh : (1 : ℝ) ≤ L := by exact_mod_cast hL
      exact Real.log_pos (by linarith)
    have hle : Real.log (2 * (L : ℝ)) ≤ Real.log (2 * (d i : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 (hcells i).1)
    have hnn : 0 ≤ Real.log (2 * (N : ℝ)) :=
      (pow_nonneg (by linarith only [hS] : 0 ≤ S) _).trans hN
    exact (div_le_div_of_nonneg_left hnn hpos hle).trans hratio
  · intro j i x hx
    apply hvar
    intro r hrF
    let k := F.equivFin ⟨r, hrF⟩
    have hk : freq k = r.val := by simp [freq, k]
    have h := (phase_variation hH hLL (hfreq i k x.val hx)).trans hphase
    simpa only [hk, ZMod.natCast_zmod_val] using h

end Green9
