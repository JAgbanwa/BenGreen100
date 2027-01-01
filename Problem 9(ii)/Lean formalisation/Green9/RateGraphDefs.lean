import Green9.RateLocalDefs

/-! # Explicit choices for graph approximation and for the parent length -/
namespace Green9
noncomputable section

def graphJ (ε : ℝ) : ℕ := ⌈1/(ε/2)⌉₊ + 1
def graphTerms (ε : ℝ) : ℕ := 16*(2*graphJ ε)^2
def graphDelta (ε : ℝ) : ℝ := ε / (10*(graphTerms ε:ℝ))
def graphK (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈(((n * graphTerms ε:ℕ):ℝ)*5)/(graphDelta ε)^2⌉₊ + 1
def graphA (n : ℕ) (ε : ℝ) : ℕ :=
  128*(2*graphJ ε)^2 + 3*884 + ⌈5*(((n * graphTerms ε:ℕ):ℝ)*894)/graphDelta ε⌉₊ + 1

def graphM (n L : ℕ) (ε : ℝ) : ℕ :=
  mixtureBound (n * graphTerms ε) L (graphDelta ε) + 1

def graphGamma (n L : ℕ) (ε : ℝ) : ℝ :=
  graphDelta ε / ((2 * graphM n L ε : ℕ):ℝ)

def graphC (S : ℝ) (n L : ℕ) (ε : ℝ) : ℕ :=
  outerBound S (graphJ ε) (graphA n ε) n (graphK n ε)
    (2 * graphM n L ε) (graphGamma n L ε)

def graphD (S : ℝ) (n L : ℕ) (ε : ℝ) : ℕ :=
  ⌈6 * graphC S n L ε * ((2 * graphM n L ε : ℕ):ℝ) / graphDelta ε⌉₊ + 1

def graphQ (S : ℝ) (n L : ℕ) (ε : ℝ) : ℕ :=
  innerBound S (graphJ ε) (graphA n ε) n (graphK n ε)
    (2 * graphM n L ε) (graphGamma n L ε) (graphD S n L ε)

def graphIntervalBound (S : ℝ) (n L : ℕ) (ε : ℝ) : ℕ :=
  graphQ S n L ε + graphC S n L ε * graphQ S n L ε * graphM n L ε + 1

def graphBound (S : ℝ) (n L : ℕ) (ε : ℝ) : ℕ :=
  graphIntervalBound S n L ε + L + 2

end
end Green9
