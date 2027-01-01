import Green9.GraphSubboxes

/-!
# The local form after freezing the frequency

For every pair of offsets the t-dependent factors involve only
t+v, t+w and t+v+w. The cutoffs, mask, original graph phase and
compensation phase all enter the bounded coefficient of (v,w).
-/
namespace Green9
noncomputable section
open Finset
open scoped BigOperators

def LocalForm (N : ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ (F G H : ℕ → ℂ) (c : ℕ → ℕ → ℂ),
    (∀ i, ‖F i‖ ≤ 1) ∧ (∀ i, ‖G i‖ ≤ 1) ∧ (∀ i, ‖H i‖ ≤ 1) ∧
    (∀ v w, ‖c v w‖ ≤ 1) ∧
    ∀ t, T t = window N (fun v w =>
      (F (t+v) * (G (t+w) * H (t+v+w)) * c v w).re)

variable {p : ℕ} [NeZero p]

def sliceMean (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D s N : ℕ)
    (z : ZMod p × ZMod p) (E : ℕ → ℕ → Finset (ZMod p × ZMod p))
    (θ : ℕ → ℕ → ZMod p) (x : ZMod p) (a b t : ℕ) : ℝ :=
  window N (fun v w =>
    if a+s*v < D ∧ b+s*w < D then
      if z ∈ E (a+s*v) (b+s*w) then 0 else
        frozenPoint f r c x ((s:ZMod p)*q) (θ a b) t
          (z.1+q*↑(a+s*v)) (z.2+q*↑(b+s*w))
    else 0)

theorem slice_local_form (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D s N : ℕ)
    (z : ZMod p × ZMod p) (E : ℕ → ℕ → Finset (ZMod p × ZMod p))
    (θ : ℕ → ℕ → ZMod p) (x : ZMod p) (a b : ℕ)
    (hf : ∀ i, |f i| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1) :
    LocalForm N (sliceMean f r c q D s N z E θ x a b) := by
  let d := (s:ZMod p)*q
  let h (v : ℕ) := z.1+q*↑(a+s*v)
  let k (w : ℕ) := z.2+q*↑(b+s*w)
  let F (i : ℕ) : ℂ := f (x + d*(i:ZMod p) + h 0) * ZMod.stdAddChar (d*(i:ZMod p)*θ a b)
  let G (i : ℕ) : ℂ := f (x + d*(i:ZMod p) + k 0)
  let H (i : ℕ) : ℂ := f (x + d*(i:ZMod p) + k 0 + h 0)
  let C (v w : ℕ) : ℂ :=
    if a+s*v < D ∧ b+s*w < D then
      if z ∈ E (a+s*v) (b+s*w) then 0 else
        c (h v) (k w) * ZMod.stdAddChar (x*r (h v) (k w)) *
          ZMod.stdAddChar (-(d*(v:ZMod p)*θ a b))
    else 0
  refine ⟨F,G,H,C,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [F,norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]
      using hf (x+d*(i:ZMod p)+h 0)
  · intro i
    simpa only [G,Complex.norm_real,Real.norm_eq_abs] using hf (x+d*(i:ZMod p)+k 0)
  · intro i
    simpa only [H,Complex.norm_real,Real.norm_eq_abs] using hf (x+d*(i:ZMod p)+k 0+h 0)
  · intro v w
    unfold C
    split
    · split
      · simp
      · simpa only [norm_mul,AddChar.norm_apply,mul_one] using hc (h v) (k w)
    · simp
  · intro t
    unfold sliceMean
    apply congrArg (window N)
    funext v w
    unfold C
    split
    · split
      · simp
      · have hv : x+d*(t:ZMod p)+h v = x+d*↑(t+v)+h 0 := by
          unfold h d
          push_cast
          ring
        have hw : x+d*(t:ZMod p)+k w = x+d*↑(t+w)+k 0 := by
          unfold k d
          push_cast
          ring
        have hvw : x+d*(t:ZMod p)+k w+h v = x+d*↑(t+v+w)+k 0+h 0 := by
          unfold k h d
          push_cast
          ring
        rw [frozen_point_absorb f r c x d (θ a b) t (h v) (k w) v, hvw, hv, hw]
    · simp

theorem frozen_local_form (f : ZMod p → ℝ) (r : ZMod p → ZMod p → ZMod p)
    (c : ZMod p → ZMod p → ℂ) (q : ZMod p) (D s N : ℕ)
    (z : ZMod p × ZMod p) (E : ℕ → ℕ → Finset (ZMod p × ZMod p))
    (θ : ℕ → ℕ → ZMod p) (x : ZMod p)
    (hf : ∀ i, |f i| ≤ 1) (hc : ∀ h k, ‖c h k‖ ≤ 1) :
    ∃ U : ℕ → ℕ → ℕ → ℝ, (∀ a b, LocalForm N (U a b)) ∧
      ∀ t, frozenBox f r c q D s N z E θ x t = window D (fun a b => U a b t) := by
  refine ⟨sliceMean f r c q D s N z E θ x,fun a b =>
    slice_local_form f r c q D s N z E θ x a b hf hc,?_⟩
  intro t
  unfold frozenBox sliceMean window clipped
  rw [expect_comm]

end
end Green9
