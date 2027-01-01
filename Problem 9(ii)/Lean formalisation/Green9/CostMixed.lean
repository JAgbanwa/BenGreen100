import Green9.CostSteps

/-!
# Growth of the graph step bounds

The two passes of matrix completion and the exponent in the mixed
estimate use only polynomial costs. The hit bounds and the box side
lengths may also depend on the target progression length.
-/
namespace Green9.Cost

variable {M n N J L K D B : ScaleInput → ℕ} {ε : ScaleInput → ℝ}

private theorem patchSize (hm : PolyCost fun x => (M x:ℝ))
    (hd : PolyCost fun x => (D x:ℝ)) (hn : PolyCost fun x => (n x:ℝ)) :
    PolyCost fun x => (patchCost (M x) (D x) (n x):ℝ) := by
  unfold patchCost offsetCount
  cost_clean
  cost_arith

private theorem passSize (hm : PolyCost fun x => (M x:ℝ))
    (hd : PolyCost fun x => (D x:ℝ)) (hb : PolyCost fun x => (B x:ℝ))
    (hl : PolyCost fun x => (L x:ℝ)) :
    PolyCost fun x => (passCost (M x) (D x) (B x) (L x):ℝ) := by
  unfold passCost
  apply patchSize hm hb
  cost_clean
  cost_arith

private theorem completionSize (hm : PolyCost fun x => (M x:ℝ))
    (hd : PolyCost fun x => (D x:ℝ)) (hl : PolyCost fun x => (L x:ℝ)) :
    PolyCost fun x => (completionCost (M x) (D x) (L x):ℝ) := by
  unfold completionCost
  apply passSize
  · apply passSize hm
    · cost_clean
      cost_arith
    · cost_clean
      cost_arith
    · exact hl
  · cost_clean
    cost_arith
  · exact Cost.const (by positivity)
  · exact hl

theorem graphLine (hj : PolyCost fun x => (J x:ℝ))
    (hl : PolyCost fun x => (L x:ℝ)) :
    PolyCost fun x => (lineCost x.S (J x) (L x):ℝ) := by
  unfold lineCost
  apply completionSize
  · unfold extensionCost
    cost_clean
    have hc := (((input.pow 1100).add (const zero_le_one)).pow 2).mul ((input.pow 18100).pow 4)
    exact (hc.pow 4).ceil.add (const zero_le_one)
  · cost_clean
    cost_arith
  · exact hl

private theorem boxHeight {r : ScaleInput → ℕ}
    (hr : LengthCost fun x => (r x:ℝ)) (hb : LengthCost fun x => (B x:ℝ))
    (hN : LengthCost fun x => (N x:ℝ)) (he : LengthCost fun x => (ε x)⁻¹)
    (ha : LengthCost fun x => amp (r x) (N x)) :
    LengthCost fun x => (height (ε x/4) (amp (r x) (N x) * 2 *
      ((B x:ℝ)*B x*((r x*N x:ℕ):ℝ) + 2*B x)):ℝ) := by
  unfold height
  cost_clean
  cost_arith

theorem mixed (hm : PolyCost fun x => (M x:ℝ))
    (hl : PolyCost fun x => (L x:ℝ)) (hn : PolyCost fun x => (n x:ℝ))
    (hN : LengthCost fun x => (N x:ℝ)) (he : LengthCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (mixedBound (M x) (L x) (n x) (N x) (ε x):ℝ) := by
  let r (x : ScaleInput) := hitBound (n x) (share (ε x/2) ((N x:ℝ)*N x))
  have hr : LengthCost fun x => (r x:ℝ) := by
    apply hit hn
    unfold share
    cost_clean
    cost_arith
  have ha : LengthCost fun x => amp (r x) (N x) := by
    unfold amp
    cost_clean
    cost_arith
  let B (x : ScaleInput) := hitBound (n x*(16*M x^2))
    (share (ε x/4) (amp (r x) (N x) * 2 * ((r x*N x:ℕ):ℝ)))
  have hb : LengthCost fun x => (B x:ℝ) := by
    unfold B
    apply hit
    · cost_clean
      cost_arith
    · unfold share
      cost_clean
      cost_arith
  let H (x : ScaleInput) := height (ε x/4) (amp (r x) (N x) * 2 *
    ((B x:ℝ)*B x*((r x*N x:ℕ):ℝ) + 2*B x))
  have hh : LengthCost fun x => (H x:ℝ) := boxHeight hr hb hN he ha
  have hp : PolyCost fun x => ((n x*(2*phaseCount (M x) (L x)):ℕ):ℝ) := by
    unfold phaseCount
    cost_clean
    cost_arith
  change LengthCost (fun x =>
    ((r x*(B x*H x^(n x*(2*phaseCount (M x) (L x)))):ℕ):ℝ))
  simp only [Nat.cast_mul,Nat.cast_pow]
  exact hr.mul (hb.mul (hh.raise hp))

theorem outer (hj : PolyCost fun x => (J x:ℝ)) (hl : PolyCost fun x => (L x:ℝ))
    (hn : PolyCost fun x => (n x:ℝ)) (hk : PolyCost fun x => (K x:ℝ))
    (hN : LengthCost fun x => (N x:ℝ)) (he : LengthCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (outerBound x.S (J x) (L x) (n x) (K x) (N x) (ε x):ℝ) := by
  unfold outerBound
  apply line (graphLine hj hl)
  · cost_clean
    cost_arith
  · exact hN
  · cost_clean
    cost_arith

theorem inner (hj : PolyCost fun x => (J x:ℝ)) (hl : PolyCost fun x => (L x:ℝ))
    (hn : PolyCost fun x => (n x:ℝ)) (hk : PolyCost fun x => (K x:ℝ))
    (hN : LengthCost fun x => (N x:ℝ)) (he : LengthCost fun x => (ε x)⁻¹)
    (hd : LengthCost fun x => (D x:ℝ)) :
    LengthCost fun x => (innerBound x.S (J x) (L x) (n x) (K x) (N x) (ε x) (D x):ℝ) := by
  have ho := outer hj hl hn hk hN he
  unfold innerBound boxesBound
  apply mixed (graphLine hj hl) hl
  · cost_clean
    cost_arith
  · exact hd
  · unfold share
    cost_clean
    exact (ho.add (const zero_le_one)).mul ((const (by positivity : 0 ≤ (3:ℝ))).mul he)

end Green9.Cost
