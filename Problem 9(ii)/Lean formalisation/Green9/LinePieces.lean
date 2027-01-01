import Green9.RowFunctions
import Green9.LineCorrelation
import Green9.SliceBound

/-! # Disjoint extraction on a single spectral graph -/
namespace Green9
noncomputable section
open scoped BigOperators Pointwise
open Finset
variable {p : ℕ} [NeZero p] {η σ : ℝ}

def lineDensity (η σ : ℝ) := η^2 * σ / 16
def rankCount (η σ : ℝ) := ⌈1 / lineDensity η σ⌉₊
def rankCost (η σ : ℝ) :=
  ⌈((1 / lineDensity η σ + 1)^2 * (sliceCost η σ / lineDensity η σ)^4)^4⌉₊ + 1

def LinePiece (η σ : ℝ) (r : ZMod p → ZMod p) (U : Finset (ZMod p)) : Prop :=
  ∃ R : ZMod p → ZMod p, (graphFourfold R).card ≤ rankCost η σ * p ∧
    ∀ x ∈ U, R x = r x

theorem extract_line (r : ZMod p → ZMod p) (E : Finset (ZMod p))
    (he : 0 < η) (hs : 0 < σ)
    (hstr : StructuredSlice η (E.image fun x => (x,r x)))
    (hm : σ * (p:ℝ) < E.card) :
    ∃ U ⊆ E, LinePiece η σ r U ∧ lineDensity η σ * (p:ℝ) ≤ U.card := by
  let T := E.image (fun x => (x,r x))
  have hcard : T.card = E.card := card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  obtain ⟨X,hx,hb,hc⟩ := select_slice he hs T hstr
  rw [hcard] at hb
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hd : 0 < lineDensity η σ := by unfold lineDensity; positivity
  have hmass : lineDensity η σ * (p:ℝ) ≤ X.card := by
    apply le_trans _ hb
    unfold lineDensity
    nlinarith only [mul_le_mul_of_nonneg_left hm.le (sq_nonneg η)]
  have hne := card_pos.mp (Nat.cast_pos.mp ((mul_pos hd hp).trans_le hmass))
  have hj (z) (hz : z ∈ X) : z.1 ∈ E ∧ r z.1 = z.2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hx hz)
    exact ⟨ha,rfl⟩
  have hinj : Set.InjOn Prod.fst (X : Set (ZMod p × ZMod p)) := by
    intro x hx' y hy' heq
    exact Prod.ext heq ((hj x hx').2.symm.trans ((congrArg r heq).trans (hj y hy').2))
  have hden : (Fintype.card (ZMod p) : ℝ) ≤ 1 / lineDensity η σ * X.card := by
    rw [ZMod.card,div_mul_eq_mul_div,one_mul,le_div_iff₀ hd,mul_comm]
    exact hmass
  have hdbl : ((X+X).card:ℝ) ≤ sliceCost η σ / lineDensity η σ * X.card := by
    apply hc.trans
    have hu : 0 ≤ sliceCost η σ := by unfold sliceCost; positivity
    rw [ZMod.card,div_mul_eq_mul_div,one_mul] at hden
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hden hu
  obtain ⟨_,hB⟩ := extend_graph X hinj hne hdbl hden
  obtain ⟨R,hR,hr⟩ := function_of_extension hB
  rw [ZMod.card] at hR
  refine ⟨X.image Prod.fst,?_,⟨R,hR,?_⟩,by rw [card_image_of_injOn hinj]; exact hmass⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hj z hz).1
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hr z.1 z.2 hz).trans (hj z hz).2.symm

theorem line_pieces (r : ZMod p → ZMod p) (D : Finset (ZMod p))
    (he : 0 < η) (hs : 0 < σ)
    (hstr : StructuredSlice η (D.image fun x => (x,r x))) :
    ∃ (V : Fin (rankCount η σ) → Finset (ZMod p)) (E : Finset (ZMod p)),
      (∀ i, LinePiece η σ r (V i)) ∧ (E.card:ℝ) ≤ σ*p ∧
        ∀ x, (if x ∈ D then (1:ℝ) else 0) = (if x ∈ E then (1:ℝ) else 0) +
          ∑ i, if x ∈ V i then (1:ℝ) else 0 := by
  refine greedy_pieces D (LinePiece η σ r) ?_ (lineDensity η σ * p)
    (σ * p) (by positivity) (rankCount η σ) ?_ ?_
  · refine ⟨fun _ => 0,zero_fourfold.trans ?_,by simp⟩
    rw [ZMod.card]
    exact Nat.le_mul_of_pos_left p (Nat.succ_pos _)
  · have hd : 0 < lineDensity η σ := by unfold lineDensity; positivity
    have hu : 1 ≤ (rankCount η σ:ℝ)*lineDensity η σ :=
      (div_le_iff₀ hd).mp (Nat.le_ceil _)
    have hd' := card_le_univ D
    rw [ZMod.card] at hd'
    rw [← mul_assoc]
    exact (show (D.card:ℝ) ≤ p by exact_mod_cast hd').trans
      (le_mul_of_one_le_left (by positivity) hu)
  · intro E hE hm
    exact extract_line r E he hs (fun _ hx => hstr _ (hx.trans (image_subset_image hE))) hm

end
end Green9
