import Green9.Matrix
import Green9.Mask
import Green9.Greedy
import Green9.Combine

/-!
# An unconditional decomposition of the bounded fourth cube dual

Each remaining summand is a bounded graph average on a domain whose
nonempty rows and columns are large and have small graph sumsets.
The approximation holds pointwise on the entire cyclic group.
-/
namespace Green9
noncomputable section
open Finset
open scoped BigOperators

def pieceCount (η δ : ℝ) : ℕ := ⌊1 / cutoff η δ⌋₊ + 1

variable {p : ℕ} [NeZero p] {S δ : ℝ}

private theorem active_decomposition (hS : 128 ≤ S) (hd : 0 < δ)
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (he : ∀ h k, c h k ≠ 0 → fineTol S / 4 ≤ ‖coeff (diff (diff f h) k) (r h k)‖) :
    ∃ V : Fin (pieceCount (fineTol S / 4) δ) → Finset (ZMod p × ZMod p),
      (∀ i, GoodPiece (fineTol S / 4) δ r (V i)) ∧
      ∀ x, |graphAverage f r c x - ∑ i, graphAverage f r (mask c (V i)) x| ≤ δ := by
  let η := fineTol S / 4
  have hη : 0 < η := div_pos (fineTol_pos (by linarith)) (by norm_num)
  have ht := cutoff_pos hη hd
  have hsize : ((active c).card : ℝ) ≤
      pieceCount η δ * (cutoff η δ * (p : ℝ)^2) := by
    have hu := card_le_univ (active c)
    rw [Fintype.card_prod, ZMod.card, ← sq] at hu
    have hu' : ((active c).card : ℝ) ≤ (p : ℝ)^2 := by exact_mod_cast hu
    apply hu'.trans
    rw [← mul_assoc]
    apply le_mul_of_one_le_left (sq_nonneg _)
    apply (div_le_iff₀ ht).mp
    unfold pieceCount
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨hr,hk⟩ := graph_slices hS f hf r c he
  have step (D : Finset (ZMod p × ZMod p)) (hD : D ⊆ active c)
      (hs : δ * (p : ℝ)^2 < D.card) :
      ∃ U ⊆ D, GoodPiece η δ r U ∧ cutoff η δ * (p : ℝ)^2 ≤ U.card := by
    apply matrix_extraction hη hd r D hs.le
    · intro i E hE
      apply hr i E
      intro z hz
      obtain ⟨_,hat,hval⟩ := mem_filter.mp (hE hz)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hD hat)).2,hval⟩
    · intro i E hE
      apply hk i E
      intro z hz
      obtain ⟨_,hat,hval⟩ := mem_filter.mp (hE hz)
      have hd' : (z.1,i) ∈ D := by
        obtain ⟨w,hw,heq⟩ := mem_image.mp hat
        rw [show (z.1,i) = w by simpa using (congrArg Prod.swap heq.symm)]
        exact hw
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hD hd')).2,hval⟩
  obtain ⟨V,R,hV,hR,hcover⟩ := greedy_pieces (active c) (GoodPiece η δ r)
    (empty_piece hη hd r) _ _ (by positivity : 0 ≤ δ * (p : ℝ)^2) _ hsize step
  exact ⟨V,hV,masked_error f r c hf hc V R hR hcover⟩

/-- Error allowed when splitting one mode into structured pieces. -/
def pieceError (S : ℝ) : ℝ := fineTol S / (4 * width S)

abbrev TermIndex (S : ℝ) :=
  Fin (width S) × Fin (pieceCount (fineTol S / 4) (pieceError S))

theorem term_count_pos (S : ℝ) : 0 < Fintype.card (TermIndex S) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- The summands involve only bounded inputs and a graph subject to
ordinary cardinality and sumset conditions. -/
def IsGraphTerm (S : ℝ) (T : ZMod p → ℝ) : Prop :=
  ∃ (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (V : Finset (ZMod p × ZMod p)),
    (∀ x, |f x| ≤ 1) ∧ (∀ h k, ‖c h k‖ ≤ 1) ∧
    GoodPiece (fineTol S / 4) (pieceError S) r V ∧ T = graphAverage f r (mask c V)

theorem dual4_decomposition (hS : 128 ≤ S) (t : ZMod p → ℝ) (ht : t ∈ dualTests p) :
    ∃ T : TermIndex S → ZMod p → ℝ, (∀ i, IsGraphTerm S (T i)) ∧
      ∀ x, |t x - ∑ i, T i x| ≤ fineTol S / 2 := by
  obtain ⟨f,hf,rfl⟩ := ht
  have hw : 0 < width S := Nat.succ_pos _
  have hd : 0 < pieceError S := by
    have ht := fineTol_pos (show 0 < S by linarith)
    unfold pieceError
    positivity
  obtain ⟨r,c,hc,he,happrox⟩ := dual4_graphs hS f hf
  choose V hV hv using fun i => active_decomposition hS hd f hf (r i) (c i) (hc i) (he i)
  let G (i) (j) := graphAverage f (r i) (mask (c i) (V i j))
  refine ⟨fun z => G z.1 z.2, fun z => ⟨f,r z.1,c z.1,V z.1 z.2,hf,hc z.1,hV z.1 z.2,rfl⟩,?_⟩
  exact nested_error hw (dual p 4 f) (fun i => graphAverage f (r i) (c i)) G
    (fineTol S) happrox hv

end
end Green9
