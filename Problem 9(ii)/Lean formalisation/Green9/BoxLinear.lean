import Green9.ClusterAdd
import Green9.Rectangles
import Green9.Concentration

/-!
# A single coefficient for the mixed differences on a box

The two addition identities for mixed differences make their centres
approximately additive in each side length. Iteration in the first
coordinate and then the second gives a bilinear phase.
-/

namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

def boxPhase {p : ℕ} [NeZero p] (R : ZMod p → ZMod p → ZMod p) (q : ZMod p) (t u : ℕ)
    (h k : ZMod p) := q * mixed R (q*t) (q*u) h k

private theorem centre_iteration (B : ℕ → ZMod p) (M : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hstep : ∀ t : ℕ, t+1 ≤ M → phaseErr (B (t+1) - (B t + B 1)) ≤ 3*d)
    (t : ℕ) (ht : 1 ≤ t) (htM : t ≤ M) :
    phaseErr (B t - (t : ZMod p) * B 1) ≤ 3*(t : ℝ)*d := by
  induction t, ht using Nat.le_induction with
  | base => simp only [Nat.cast_one, one_mul, sub_self, phaseErr_zero, mul_one]; positivity
  | succ t ht ih =>
    have hsplit : B (t+1) - (t+1 : ℕ) * B 1 =
        B (t+1) - (B t + B 1) + (B t - (t : ZMod p) * B 1) := by
      push_cast
      ring
    rw [hsplit]
    refine (phaseErr_add _ _).trans ((add_le_add (hstep t htM) (ih (by omega))).trans_eq ?_)
    push_cast
    ring

private theorem centre_error (B : ℕ → ℕ → ZMod p) (M : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hx : ∀ t u : ℕ, t+1 ≤ M → u ≤ M →
      phaseErr (B (t+1) u - (B t u + B 1 u)) ≤ 3*d)
    (hy : ∀ u : ℕ, 1 ≤ M → u+1 ≤ M →
      phaseErr (B 1 (u+1) - (B 1 u + B 1 1)) ≤ 3*d)
    (t u : ℕ) (ht : 1 ≤ t) (hu : 1 ≤ u) (htM : t ≤ M) (huM : u ≤ M) :
    phaseErr (B t u - (t : ZMod p)*(u : ZMod p)*B 1 1) ≤ (3*(t : ℝ) + 3*t*u)*d := by
  have ha := centre_iteration (fun s => B s u) M d hd
    (fun s hs => hx s u hs huM) t ht htM
  have hb := centre_iteration (B 1) M d hd
    (fun s => hy s (ht.trans htM)) u hu huM
  have hsplit : B t u - (t : ZMod p)*(u : ZMod p)*B 1 1 =
      B t u - t * B 1 u + t * (B 1 u - u * B 1 1) := by ring
  rw [hsplit]
  refine (phaseErr_add _ _).trans ?_
  have hmul := (phaseErr_nat_mul t _).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  exact (add_le_add ha hmul).trans_eq (by ring)

theorem box_linear (R : ZMod p → ZMod p → ZMod p) (q : ZMod p) (M L : ℕ)
    (d : ℝ) (hd : 0 ≤ d) (hL : 3*884 < L)
    (hc : ∀ t u : ℕ, t ≤ M → u ≤ M → ∃ b,
      L * (clusterBad (boxPhase R q t u) d b).card ≤ 884*p^2) :
    ∃ β : ZMod p, ∀ t u : ℕ, t ≤ M → u ≤ M →
      L * (clusterBad (boxPhase R q t u) ((1+3*(t:ℝ)+3*t*u)*d)
        ((t : ZMod p)*u*β)).card ≤ 884*p^2 := by
  have hex (t u : ℕ) : ∃ b, t ≤ M → u ≤ M →
      L * (clusterBad (boxPhase R q t u) d b).card ≤ 884*p^2 := by
    by_cases h : t ≤ M ∧ u ≤ M
    · obtain ⟨b,hb⟩ := hc t u h.1 h.2
      exact ⟨b, fun _ _ => hb⟩
    exact ⟨0, fun ht hu => (h ⟨ht,hu⟩).elim⟩
  choose B hB using hex
  let W (t u : ℕ) (z : ZMod p × ZMod p) := boxPhase R q t u z.1 z.2
  have hx (t u : ℕ) (ht : t+1 ≤ M) (hu : u ≤ M) :
      phaseErr (B (t+1) u - (B t u + B 1 u)) ≤ 3*d := by
    refine cluster_add (W (t+1) u) (W t u) (W 1 u) (Equiv.addRight (q*t,0)) d _ _ _
      hL ?_ (hB _ _ ht hu) (hB _ _ (by omega) hu) (hB _ _ (by omega) hu)
    intro z
    change boxPhase R q (t+1) u z.1 z.2 =
      boxPhase R q t u z.1 z.2 + boxPhase R q 1 u (z.1+q*t) (z.2+0)
    simp only [boxPhase, Nat.cast_add, Nat.cast_one, mul_add, add_zero, mixed_add_left]
  have hy (u : ℕ) (ht : 1 ≤ M) (hu : u+1 ≤ M) :
      phaseErr (B 1 (u+1) - (B 1 u + B 1 1)) ≤ 3*d := by
    refine cluster_add (W 1 (u+1)) (W 1 u) (W 1 1) (Equiv.addRight (0,q*u)) d _ _ _
      hL ?_ (hB _ _ ht hu) (hB _ _ ht (by omega)) (hB _ _ ht ht)
    intro z
    change boxPhase R q 1 (u+1) z.1 z.2 =
      boxPhase R q 1 u z.1 z.2 + boxPhase R q 1 1 (z.1+0) (z.2+q*u)
    simp only [boxPhase, Nat.cast_add, Nat.cast_one, mul_add, add_zero, mixed_add_right]
  refine ⟨B 1 1, ?_⟩
  intro t u ht hu
  by_cases ht0 : t = 0
  · subst t
    simp [clusterBad, boxPhase, mixed, add_comm, not_lt_of_ge hd]
  by_cases hu0 : u = 0
  · subst u
    have hpos : 0 ≤ (1+3*(t : ℝ))*d := by positivity
    simp [clusterBad, boxPhase, mixed, not_lt_of_ge hpos]
  have he := centre_error B M d hd hx hy t u (by omega) (by omega) ht hu
  refine le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) (hB t u ht hu)
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! h
  have hsum := (phaseErr_add _ _).trans (add_le_add h he)
  rw [sub_add_sub_cancel] at hsum
  exact (not_lt_of_ge (hsum.trans_eq (by ring))) (mem_filter.mp hz).2

end Green9
