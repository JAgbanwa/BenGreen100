import Green9.RateDefs
import Green9.GraphCompletion
import Green9.BoxBudget

/-! # Explicit step bounds for the common family of graph tests -/
namespace Green9
noncomputable section

def lineBound (M n N : ℕ) (ε : ℝ) : ℕ :=
  let B := hitBound n (share (ε/2) N)
  let H := height (ε/2) ((B:ℝ)*B*N)
  B * H^(n*M^2)

def mixedBound (M L n N : ℕ) (ε : ℝ) : ℕ :=
  let r := hitBound n (share (ε/2) ((N:ℝ)*N))
  let B := hitBound (n*(16*M^2)) (share (ε/4) (amp r N * 2 * ((r*N:ℕ):ℝ)))
  let H := height (ε/4) (amp r N * 2 * ((B:ℝ)*B*((r*N:ℕ):ℝ) + 2*B))
  r * (B * H^(n*(2*phaseCount M L)))

def boxesBound (S : ℝ) (J L n N : ℕ) (ε : ℝ) : ℕ :=
  mixedBound (lineCost S J L) L (n * (16*(2*J)^2)) N ε

/-- This controls the sample-dependent step and is independent of D. -/
def outerBound (S : ℝ) (J L n K N : ℕ) (ε : ℝ) : ℕ :=
  lineBound (lineCost S J L) (n * (16*(2*J)^2) * (K*2)) N (ε/3)

/-- This controls the initial step after the side length D is chosen. -/
def innerBound (S : ℝ) (J L n K N : ℕ) (ε : ℝ) (D : ℕ) : ℕ :=
  boxesBound S J L n D (share (ε/3) (outerBound S J L n K N ε))

end
end Green9
