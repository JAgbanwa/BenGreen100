import Green9.CommonCover
import Green9.LineCombination
import Green9.LineFlattening
import Green9.BlockMass
import Green9.OscillationError

/-!
# Oscillation of arbitrary bounded sums of line averages

One step works for every initial point. Within each parameter block the
actual partition, including its set of frequencies, can depend on that
point. The same partition works for every test in the given family.
-/
namespace Green9
noncomputable section
open Finset
open scoped BigOperators

theorem line_cover (M n K H L : ℕ) [NeZero (4*M)]
    (hM : 0 < M) (hL : 0 < L) (hH : 16*L ≤ H)
    (η d δ W D : ℝ) (he : 0 < η) (hd : 0 ≤ d) (hδ : 0 < δ)
    (ht : 16*η*W ≤ d^2)
    (hr : Real.log (2 * ((4*M:ℕ):ℝ)) / Real.log (2 * (L:ℝ)) ≤ D) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] {κ ι : Type} [Fintype κ] [Fintype ι],
      Fintype.card κ ≤ n →
      H^⌈Fintype.card ι * (4*W / η)⌉₊ * L ≤ M →
      ∀ (G c : κ → ZMod p → ℂ) (r : κ → ZMod p → ZMod p) (a : ι → κ → ℂ),
      (∀ i, ∑ j, ‖a i j‖ ≤ W) → (∀ j x, ‖G j x‖ ≤ 1) → (∀ j x, ‖c j x‖ ≤ 1) →
      (∀ j, (graphFourfold (r j)).card ≤ K*p) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∀ (x : ZMod p) (l : ℕ), M ≤ l → l < 2*M →
      ∃ (m : ℕ) (v : Fin m → ZMod (4*M) → ℝ) (b : ι → Fin m → ℝ),
        (∀ k, GoodCell (4*M) (4*M) D (v k)) ∧
        (∀ t, ∑ k, v k t = indicator (4*M) (progression 1 1 l) t) ∧
        ∀ i, oscillation v (b i) (fun t =>
           (∑ j, a i j * lineMean (G j) (c j) (r j) (x+(q:ZMod p)*t.val)).re) 1 ≤
           (2*M*W*δ + (d + (4*W)*(32*(L:ℝ)/H))) *
             (𝔼 t, indicator (4*M) (progression 1 1 l) t) := by
  obtain ⟨B,hB⟩ := line_flattening K n M δ hδ
  refine ⟨B,?_⟩
  intro p hp κ ι hκ hι hn hsize G c r a ha hg hc hgraph
  obtain ⟨q,hq,hq',hf⟩ := hB hn r hgraph
  refine ⟨q,hq,hq',?_⟩
  intro x l hlo hhi
  obtain ⟨hP,hval,hmean⟩ := block_mass M l hM hlo hhi
  choose C hC herr using fun i => line_combination G c r (a i) W (ha i) hg hc q x
    hM δ hδ.le (fun j b u hu => hf j b u hu.le)
  have he' : η*(4*W) ≤ d^2 * (𝔼 t, indicator (4*M) (progression 1 1 l) t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmean (sq_nonneg d))
    linarith
  obtain ⟨m,v,b,hv,hm,ho⟩ := series_cover C hC he hd he' hP (by decide)
    hL hH (hsize.trans hlo) hr
  refine ⟨m,v,b,hv,hm,?_⟩
  intro i
  refine oscillation_error v (b i) _ _ _ _ _ (fun k t => (hv k).nonneg t) hm ?_ (ho i)
  intro t h
  have hh := (Complex.abs_re_le_norm _).trans (herr i t.val (hval t.val h))
  simpa only [Complex.sub_re,ZMod.natCast_zmod_val] using hh

end
end Green9
