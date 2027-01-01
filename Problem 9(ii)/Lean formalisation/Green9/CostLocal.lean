import Green9.CostSteps
import Green9.RateLocalDefs

/-!
# Growth of the local cover threshold

The line count and the exponent needed to choose the intermediate
length have polynomial cost. Only the length itself, the precision
for flattening and the final step need the length-dependent bound.
-/

namespace Green9.Cost
variable {n L : ScaleInput → ℕ} {ε η σ : ScaleInput → ℝ}

private theorem eta_inv (he : PolyCost fun x => (ε x)⁻¹) :
    PolyCost fun x => (fitEta (ε x))⁻¹ := by
  have hc : PolyCost fun x => 8192 * (ε x)⁻¹ + 1 := by cost_arith
  apply hc.mono
  intro x
  obtain ⟨_,_,h,_⟩ := he.choose_spec x
  by_cases hz : ε x = 0
  · simp [fitEta,hz]
  rw [fitEta, inv_div, add_div, div_self hz, div_eq_mul_inv]
  exact ⟨by positivity,le_rfl⟩

private theorem mode_count (he : PolyCost fun x => (η x)⁻¹) :
    PolyCost fun x => (modes (η x):ℝ) := by
  unfold modes
  cost_clean
  cost_arith

private theorem rank_count (he : PolyCost fun x => (η x)⁻¹)
    (hs : PolyCost fun x => (σ x)⁻¹) :
    PolyCost fun x => (rankCount (η x) (σ x):ℝ) := by
  unfold rankCount lineDensity
  cost_clean
  cost_arith

private theorem rank_cost (he : PolyCost fun x => (η x)⁻¹)
    (hs : PolyCost fun x => (σ x)⁻¹) :
    PolyCost fun x => (rankCost (η x) (σ x):ℝ) := by
  have hd : PolyCost fun x => (lineDensity (η x) (σ x))⁻¹ := by
    unfold lineDensity
    cost_clean
    cost_arith
  have hc : PolyCost fun x => sliceCost (η x) (σ x) := by
    unfold sliceCost
    cost_clean
    exact (Cost.const (by positivity : 0 ≤ (2:ℝ)^90)).mul ((hs.pow 7).mul (he.pow 70))
  have ho : PolyCost fun _ => 1 := Cost.const zero_le_one
  simp only [rankCost,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul]
  exact ((((hd.add ho).pow 2).mul ((hc.mul hd).pow 4)).pow 4).ceil.add ho

private theorem local_length (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ))
    (he : PolyCost fun x => (ε x)⁻¹) (hw : PolyCost fun x => fitWeight (ε x)) :
    LengthCost fun x => (fitLength (n x) (L x) (ε x):ℝ) := by
  simp only [fitLength,Nat.cast_mul,Nat.cast_pow]
  apply Cost.mul _ hL
  apply Cost.raise
  · unfold fitHeight
    cost_clean
    cost_arith
  · unfold fitAlpha
    cost_clean
    cost_arith

theorem local_bound (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ))
    (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (localBound (n x) (L x) (ε x):ℝ) := by
  have hη := eta_inv he
  have hm := mode_count hη
  have hσ : PolyCost fun x => (fitSigma (ε x))⁻¹ := by
    unfold fitSigma share
    cost_clean
    cost_arith
  have hr := rank_count hη hσ
  have hw : PolyCost fun x => fitWeight (ε x) := by
    unfold fitWeight localMass
    exact ((Cost.const (by norm_num : (0:ℝ) ≤ 64)).mul hm).mul hr
  have hl := local_length hn hL he hw
  simp only [localBound,linesBound,Nat.cast_mul]
  apply Cost.mul _ hl
  refine Cost.line (rank_cost hη hσ) ?_ hl ?_
  · unfold fitCount
    cost_clean
    exact hn.mul (hm.mul hr)
  · unfold fitDelta share
    cost_clean
    cost_arith

theorem mixture (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ))
    (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (mixtureBound (n x) (L x) (ε x):ℝ) := by
  unfold mixtureBound
  refine local_bound ?_ hL ?_
  · unfold fitSamples
    cost_clean
    cost_arith
  · cost_clean
    cost_arith

end Green9.Cost
