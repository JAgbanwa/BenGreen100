import Green9.WindowApprox
import Green9.Freeze
import Green9.SampledBoxes

/-!
# Replacing the varying phase on a translated box

There are three error terms. They come from shifting the boundary,
holding the frequency fixed on each smaller box, and deleting the
marked entries. The estimate holds uniformly in the initial point.
-/
namespace Green9
open Finset
open scoped BigOperators
noncomputable section
variable {p : ℕ} [NeZero p]

def frozenBox (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D s N : ℕ)
    (z : ZMod p × ZMod p) (E : ℕ → ℕ → Finset (ZMod p × ZMod p))
    (θ : ℕ → ℕ → ZMod p) (x : ZMod p) (t : ℕ) : ℝ :=
  window N (fun v w => clipped D (s*v) (s*w) (fun a b =>
    if z ∈ E (a+s*v) (b+s*w) then 0 else
      frozenPoint f r c x ((s:ZMod p)*q) (θ a b) t
        (z.1+q*↑(a+s*v)) (z.2+q*↑(b+s*w))))

theorem freeze_box (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D s N : ℕ)
    (z : ZMod p × ZMod p) (E : ℕ → ℕ → Finset (ZMod p × ZMod p))
    (θ : ℕ → ℕ → ZMod p) (ε : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1)
    (hD : 0 < D) (hN : 0 < N) (he : 0 ≤ ε)
    (hθ : ∀ a b v w : ℕ, v ≤ N → w ≤ N →
      a+s*v ≤ D → b+s*w ≤ D → z ∉ E (a+s*v) (b+s*w) →
      phaseErr (((s:ZMod p)*q) * (r (z.1+q*↑(a+s*v)) (z.2+q*↑(b+s*w)) - θ a b)) ≤ ε)
    (x : ZMod p) (t : ℕ) :
    |boxMean f r c q D z (x + (s:ZMod p)*q*t) - frozenBox f r c q D s N z E θ x t| ≤
      6*s*(N:ℝ)/D + t*ε + window D (fun a b => if z ∈ E a b then 1 else 0) := by
  let F (a b : ℕ) := boxPoint f r c (x + (s:ZMod p)*q*t) (z.1+q*a) (z.2+q*b)
  let g (a b : ℕ) : ℝ := if z ∈ E a b then 1 else 0
  have hb (a b) : |F a b| ≤ 1 := box_point_bound _ _ _ hf hc _ _ _
  have hg (a b) : 0 ≤ g a b := by unfold g; split <;> norm_num
  let G (v w a b : ℕ) := if z ∈ E (a+s*v) (b+s*w) then 0 else
    frozenPoint f r c x ((s:ZMod p)*q) (θ a b) t
      (z.1+q*↑(a+s*v)) (z.2+q*↑(b+s*w))
  refine window_subboxes F g G D s N hD hN hb hg ((t:ℝ)*ε) (by positivity) ?_
  intro v w hv hw a b ha hb'
  unfold G g
  split
  · rw [sub_zero]
    exact (hb _ _).trans (le_add_of_nonneg_left (by positivity))
  · rename_i hz
    rw [add_zero]
    exact freeze_point f r c hf hc x _ _ t _ _ ε (hθ a b v w hv.le hw.le ha.le hb'.le hz)

end
end Green9
