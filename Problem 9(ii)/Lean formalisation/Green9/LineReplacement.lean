import Green9.ComplexExtraction
import Green9.LineCorrelation
import Green9.LinePieces

/-!
# Replacing one spectral graph by full controlled lines

The active frequency of a single rank has a large coefficient on its
slice. Extract disjoint structured pieces, retain the old coefficients
on each piece, and bound the discarded average by the remaining density.
-/
namespace Green9
open Finset
open scoped BigOperators
variable {p : ℕ} [NeZero p] {η σ : ℝ}

private theorem line_mask_error {m : ℕ} (G c : ZMod p → ℂ) (r : ZMod p → ZMod p)
    (hG : ∀ x, ‖G x‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1)
    (V : Fin m → Finset (ZMod p)) (E : Finset (ZMod p))
    (hE : (E.card : ℝ) ≤ σ*p) (R : Fin m → ZMod p → ZMod p)
    (hR : ∀ i w, w ∈ V i → R i w = r w)
    (hpart : ∀ w, (if w ∈ univ.filter (fun u => c u ≠ 0) then (1:ℝ) else 0) =
      (if w ∈ E then (1:ℝ) else 0) + ∑ i, if w ∈ V i then (1:ℝ) else 0) (x : ZMod p) :
    ‖lineMean G c r x - ∑ i, lineMean G (fun w => if w ∈ V i then c w else 0) (R i) x‖
      ≤ σ := by
  let W (w : ZMod p) := G (x+w) * c w * ZMod.stdAddChar (x*r w)
  have he (w : ZMod p) :
      ‖W w - ∑ i, G (x+w) * (if w ∈ V i then c w else 0) * ZMod.stdAddChar (x*R i w)‖ ≤
        if w ∈ E then (1:ℝ) else 0 := by
    have hact : Complex.ofReal (if w ∈ univ.filter (fun u => c u ≠ 0) then (1:ℝ) else 0) *
        W w = W w := by
      by_cases hw : c w = 0 <;> simp [W,hw]
    rw [hpart,Complex.ofReal_add,Complex.ofReal_sum,add_mul,sum_mul] at hact
    have ht (i : Fin m) :
        G (x+w) * (if w ∈ V i then c w else 0) * ZMod.stdAddChar (x*R i w) =
        Complex.ofReal (if w ∈ V i then (1:ℝ) else 0) * W w := by
      by_cases hw : w ∈ V i
      · simp [W,hw,hR i w hw]
      · simp [hw]
    simp only [ht]
    rw [sub_eq_of_eq_add hact.symm]
    split
    · simp only [Complex.ofReal_one,one_mul,W,norm_mul,norm_char,mul_one]
      exact mul_le_one₀ (hG _) (norm_nonneg _) (hc _)
    · simp
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  apply le_trans _ ((div_le_iff₀ hp).mpr hE)
  have hmean : (𝔼 w, if w ∈ E then (1:ℝ) else 0) = (E.card : ℝ) / p := by
    rw [Fintype.expect_eq_sum_div_card,ZMod.card]
    simp
  rw [← hmean]
  simp only [lineMean, ← expect_sum_comm, ← expect_sub_distrib]
  exact (complex_expect_norm _).trans (expect_le_expect (fun w _ => he w))

theorem line_replacement (F G H c : ZMod p → ℂ) (r : ZMod p → ZMod p)
    (he : 0 < η) (he1 : η ≤ 1) (hs : 0 < σ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (hH : ∀ x, ‖H x‖ ≤ 1)
    (hc : ∀ x, ‖c x‖ ≤ 1)
    (hlarge : ∀ w, c w ≠ 0 → η ≤ ‖cCoeff (fun x => F x * H (x+w)) (r w)‖) :
    ∃ (R : Fin (rankCount η σ) → ZMod p → ZMod p) (d : Fin (rankCount η σ) → ZMod p → ℂ),
      (∀ i, (graphFourfold (R i)).card ≤ rankCost η σ * p) ∧
      (∀ i w, ‖d i w‖ ≤ 1) ∧
      ∀ x, ‖lineMean G c r x - ∑ i, lineMean G (d i) (R i) x‖ ≤ σ := by
  let D := univ.filter (fun w => c w ≠ 0)
  have hstr : StructuredSlice η (D.image fun x => (x,r x)) := by
    refine complex_slice F H _ he he1 hF hH ?_
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact hlarge w (mem_filter.mp hw).2
  obtain ⟨V,E,hV,hE,hpart⟩ := line_pieces r D he hs hstr
  unfold LinePiece at hV
  choose R hR hr using hV
  refine ⟨R,fun i w => if w ∈ V i then c w else 0,hR,?_,
    line_mask_error G c r hG hc V E hE R hr hpart⟩
  intro i w
  change ‖if w ∈ V i then c w else 0‖ ≤ 1
  split
  · exact hc w
  · simp

end Green9
