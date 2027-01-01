import Green9.RowSelection
import Green9.SliceBound
import Green9.Prune

/-!
# Simultaneously controlling rows and columns

A second extraction in the transposed matrix preserves the upper
sumset bounds of the first extraction. Pruning thin slices restores a
uniform lower bound on every nonempty row and column.
-/
namespace Green9
noncomputable section
open Finset
open scoped Pointwise

def retained (η δ : ℝ) : ℝ := η^2 * δ / 16
def cutoff (η δ : ℝ) : ℝ := retained η (retained η δ) / 4

theorem retained_pos {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    0 < retained η δ := by unfold retained; positivity

theorem cutoff_pos {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    0 < cutoff η δ :=
  div_pos (retained_pos hη (retained_pos hη hd)) (by norm_num)

variable {p : ℕ} [NeZero p] {η δ : ℝ}

def GoodRows (B τ : ℝ) (r : ZMod p → ZMod p → ZMod p)
    (V : Finset (ZMod p × ZMod p)) : Prop :=
  ∀ i, (degree V i = 0 ∨ τ * p ≤ degree V i) ∧
    ((row r V i + row r V i).card : ℝ) ≤ B * p

def GoodPiece (η δ : ℝ) (r : ZMod p → ZMod p → ZMod p)
    (V : Finset (ZMod p × ZMod p)) : Prop :=
  GoodRows (sliceCost η δ) (cutoff η δ) r V ∧
  GoodRows (sliceCost η (retained η δ)) (cutoff η δ) (flip r) (swapSet V)

private theorem goodRows_empty (B τ : ℝ) (hB : 0 ≤ B)
    (r : ZMod p → ZMod p → ZMod p) : GoodRows B τ r ∅ := by
  intro i
  have he : row r ∅ i = ∅ := by ext; simp [row]
  refine ⟨Or.inl (by simp [degree]),?_⟩
  simpa only [he, empty_add, card_empty, Nat.cast_zero] using
    (mul_nonneg hB (Nat.cast_nonneg p))

theorem empty_piece (hη : 0 < η) (hd : 0 < δ) (r : ZMod p → ZMod p → ZMod p) :
    GoodPiece η δ r ∅ := by
  have hret := retained_pos hη hd
  refine ⟨goodRows_empty _ _ (by unfold sliceCost; positivity) _, ?_⟩
  rw [show swapSet (∅ : Finset (ZMod p × ZMod p)) = ∅ by simp [swapSet]]
  exact goodRows_empty _ _ (by unfold sliceCost; positivity) _

private theorem pass_rows (r : ZMod p → ZMod p → ZMod p)
    {D V : Finset (ZMod p × ZMod p)} (hVD : V ⊆ D) {B τ : ℝ}
    (hd : ∀ i, degree V i = 0 ∨ τ * p ≤ degree V i)
    (hu : ∀ i, ((row r D i + row r D i).card : ℝ) ≤ B * p) :
    GoodRows B τ r V := by
  intro i
  have sub := row_mono r hVD i
  refine ⟨hd i, le_trans ?_ (hu i)⟩
  exact_mod_cast card_le_card (Finset.add_subset_add sub sub)

theorem matrix_extraction (hη : 0 < η) (hd : 0 < δ)
    (r : ZMod p → ZMod p → ZMod p) (D : Finset (ZMod p × ZMod p))
    (hD : δ * (p : ℝ)^2 ≤ D.card)
    (hr : ∀ i, StructuredSlice η (row r D i))
    (hc : ∀ i, StructuredSlice η (row (flip r) (swapSet D) i)) :
    ∃ V ⊆ D, GoodPiece η δ r V ∧ cutoff η δ * (p : ℝ)^2 ≤ V.card := by
  have hret := retained_pos hη hd
  have ht := cutoff_pos hη hd
  obtain ⟨U,hu,huc,hrow⟩ := select_rows r D hη hd
    (show 0 ≤ sliceCost η δ by unfold sliceCost; positivity)
    hD (fun i => select_slice hη hd _ (hr i))
  have huc' : retained η δ * (p : ℝ)^2 ≤ (swapSet U).card := by
    rw [swapSet_card]
    exact huc
  have hcol (i) : StructuredSlice η (row (flip r) (swapSet U) i) :=
    fun E he => hc i E (he.trans (row_mono _ (swapSet_mono hu) _))
  obtain ⟨W,hw,hwc,hc'⟩ := select_rows (flip r) (swapSet U) hη hret
    (show 0 ≤ sliceCost η (retained η δ) by unfold sliceCost; positivity)
    huc' (fun i => select_slice hη hret _ (hcol i))
  have hw' := swapSet_mono hw
  rw [swapSet_invol] at hw'
  obtain ⟨V,hv,hvc,hd1,hd2⟩ := prune (swapSet W) (cutoff η δ * p) (by positivity)
  have hv' := swapSet_mono hv
  rw [swapSet_invol] at hv'
  refine ⟨V, (hv.trans hw').trans hu, ⟨pass_rows _ (hv.trans hw') hd1 hrow,
    pass_rows _ hv' hd2 hc'⟩, ?_⟩
  rw [swapSet_card, ZMod.card] at hvc
  change retained η (retained η δ) * (p : ℝ)^2 ≤ W.card at hwc
  have hpos := mul_nonneg ht.le (sq_nonneg (p : ℝ))
  unfold cutoff at hvc hpos ⊢
  linarith only [hvc, hwc, hpos]

end
end Green9
