import Green9.APFourier
import Green9.APMap
import Green9.APGlue
import Green9.LineCombination
import Green9.LineFlattening

/-!
# Shared exact partition for bounded sums of line averages

The bound on the parent size is independent of the ambient modulus.
The progression starting points, steps and lengths in the conclusion
are ordinary natural numbers.
-/
namespace Green9
open Finset
open scoped BigOperators

theorem lines_fit (M n K H L : ℕ) [NeZero (4*M)]
    (hM : 0 < M) (hL : 0 < L) (hH : 16*L ≤ H)
    (η d δ W : ℝ) (he : 0 < η) (hd : 0 ≤ d) (hδ : 0 < δ)
    (ht : 16*η*W ≤ d^2) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] {κ ι : Type} [Fintype κ] [Fintype ι],
      Fintype.card κ ≤ n →
      H^⌈Fintype.card ι * (4*W / η)⌉₊ * L ≤ M →
      ∀ (G c : κ → ZMod p → ℂ) (r : κ → ZMod p → ZMod p) (a : ι → κ → ℂ),
      (∀ i, ∑ j, ‖a i j‖ ≤ W) → (∀ j x, ‖G j x‖ ≤ 1) → (∀ j x, ‖c j x‖ ≤ 1) →
      (∀ j, (graphFourfold (r j)).card ≤ K*p) →
      ∀ l : ℕ, B ≤ l →
      APFit (range l) (fun i t => (∑ j, a i j * lineMean (G j) (c j) (r j) t).re)
        L (2*M*W*δ + (d + (4*W)*(32*(L:ℝ)/H))) := by
  obtain ⟨B,hB⟩ := line_flattening K n M δ hδ
  refine ⟨B*M,?_⟩
  intro p hp κ ι hκ hι hn hsize G c r a ha hg hc hgraph l hl
  obtain ⟨q,hq,hq',hf⟩ := hB hn r hgraph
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

end Green9
