import Green9.RateBounds
import Green9.LocalFamily

/-! # Explicit size thresholds for local forms and their averages -/
namespace Green9
noncomputable section

def fitEta (ε : ℝ) : ℝ := ε / (8192 + ε)
def fitSigma (ε : ℝ) : ℝ := share (ε/8192) (modes (fitEta ε))
def fitWeight (ε : ℝ) : ℝ := localMass (fitEta ε) (fitSigma ε)
def fitAlpha (ε : ℝ) : ℝ := (ε/4)^2 / (16*(fitWeight ε + 1))

def fitHeight (L : ℕ) (ε : ℝ) : ℕ :=
  16*L + ⌈(4*fitWeight ε * (32*(L:ℝ))) / (ε/4)⌉₊

def fitLength (n L : ℕ) (ε : ℝ) : ℕ :=
  fitHeight L ε ^ ⌈(n:ℝ) * (4*fitWeight ε / fitAlpha ε)⌉₊ * L

def fitDelta (n L : ℕ) (ε : ℝ) : ℝ :=
  share (ε/4) (2*fitLength n L ε * fitWeight ε)

def fitCount (n : ℕ) (η σ : ℝ) : ℕ := n * (modes η * rankCount η σ)

def linesBound (M n K : ℕ) (δ : ℝ) : ℕ := lineBound K n M δ * M

def localBound (n L : ℕ) (ε : ℝ) : ℕ :=
  linesBound (fitLength n L ε) (fitCount n (fitEta ε) (fitSigma ε))
    (rankCost (fitEta ε) (fitSigma ε)) (fitDelta n L ε)

def fitSamples (ε : ℝ) : ℕ := ⌈5/(ε/2)^2⌉₊

def mixtureBound (n L : ℕ) (ε : ℝ) : ℕ :=
  localBound (n * fitSamples ε) L (ε/2)

end
end Green9
