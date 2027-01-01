import Green9.CostBudget
import Green9.CostLocal
import Green9.CostMixed

/-!
# Growth of the parent threshold

Only counts bounded by a fixed power of S enter the exponents. The
cost of choosing steps may depend on the target length, since it is
used for the next tolerance and never as an exponent.
-/
namespace Green9.Cost

variable {n L : ScaleInput → ℕ} {ε : ScaleInput → ℝ}

theorem graph_m (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (graphM (n x) (L x) (ε x):ℝ) := by
  have ht := graph_terms he
  have hcount : PolyCost fun x => ((n x * graphTerms (ε x):ℕ):ℝ) := by
    simp only [Nat.cast_mul]
    exact hn.mul ht
  have hm := mixture hcount hL (graph_delta he)
  simp only [graphM,Nat.cast_add,Nat.cast_one]
  exact hm.add (const zero_le_one)

theorem graph_gamma (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (graphGamma (n x) (L x) (ε x))⁻¹ := by
  have hm := graph_m hn hL he
  have hd := graph_delta he
  unfold graphGamma
  cost_clean
  cost_arith

theorem graph_c (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (graphC x.S (n x) (L x) (ε x):ℝ) := by
  have hm := graph_m hn hL he
  unfold graphC
  refine outer (graph_j he) (graph_a hn he) hn (graph_k hn he) ?_ (graph_gamma hn hL he)
  cost_clean
  cost_arith

theorem graph_d (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (graphD x.S (n x) (L x) (ε x):ℝ) := by
  have hm := graph_m hn hL he
  have hc := graph_c hn hL he
  have hd := graph_delta he
  unfold graphD
  cost_clean
  have two : LengthCost (fun _ => 2) := const (by norm_num)
  have six : LengthCost (fun _ => 6) := const (by norm_num)
  exact ((((six.mul hc).mul (two.mul hm)).mul hd.scale).ceil).add (const zero_le_one)

theorem graph_q (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (graphQ x.S (n x) (L x) (ε x):ℝ) := by
  have hm := graph_m hn hL he
  unfold graphQ
  refine inner (graph_j he) (graph_a hn he) hn (graph_k hn he) ?_
    (graph_gamma hn hL he) (graph_d hn hL he)
  cost_clean
  cost_arith

theorem graph_bound (hn : PolyCost fun x => (n x:ℝ))
    (hL : LengthCost fun x => (L x:ℝ)) (he : PolyCost fun x => (ε x)⁻¹) :
    LengthCost fun x => (graphBound x.S (n x) (L x) (ε x):ℝ) := by
  have hm := graph_m hn hL he
  have hq := graph_q hn hL he
  have hc := graph_c hn hL he
  unfold graphBound graphIntervalBound
  cost_clean
  have two : LengthCost (fun _ => 2) := const (by norm_num)
  exact (((hq.add ((hc.mul hq).mul hm)).add (const zero_le_one)).add hL).add two

theorem target : LengthCost (fun x => (graphBound x.S ⌈x.S^2000⌉₊ x.L (1/x.S^2000) : ℝ)) :=
  graph_bound target_list length target_accuracy

end Green9.Cost
