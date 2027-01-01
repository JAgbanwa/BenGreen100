import Green9.PowerReturn
import Green9.RateBounds
import Green9.DefectStep
import Green9.DefectIteration

/-!
# Simultaneous flattening of one-dimensional graphs

Choose a multiplier q making the additive defects of all rows small.
A second multiplier m controls the resulting linear parts through
simultaneous recurrence of squares. Both multipliers have bounds
independent of the modulus.
-/

namespace Green9
open Finset

theorem rate_line_flattening (M n N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ {p : ℕ} [NeZero p] {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ f : ι → ZMod p → ZMod p, (∀ i, (graphFourfold (f i)).card ≤ M*p) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ lineBound M n N ε ∧ ∀ i (k : ZMod p) (u : ℕ), u ≤ N →
        phaseErr ((s : ZMod p) * (f i (k + (s : ZMod p)*u) - f i k)) ≤ ε := by
  have he' : 0 < ε/2 := half_pos he
  let η := share (ε/2) N
  obtain ⟨hη,hlin⟩ := share_spec he' (Nat.cast_nonneg N)
  let B := hitBound n η
  let H := height (ε/2) ((B:ℝ)*B*N)
  obtain ⟨hH,herr⟩ := height_spec (A := (B:ℝ)*B*N) he'
  have hpos : 0 < H := lt_of_lt_of_le (by decide : 0 < 16) hH
  intro p hp ι hι hn f hf
  let e := Fintype.equivFin ι
  obtain ⟨q,hq,hq',_,hd⟩ := defect_step (fun j => f (e.symm j))
    (fun j => hf (e.symm j)) ∅ hH
  have hqmax : q ≤ H^(n*M^2) := by
    rw [card_empty, Nat.add_zero] at hq'
    exact hq'.trans (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right _ hn))
  have hdef (i : ι) (a b : ZMod p) :
      phaseErr ((q : ZMod p) * (f i (a+b) + f i 0 - (f i a + f i b))) ≤ 32/(H : ℝ) := by
    simpa only [phaseErr, e.symm_apply_apply] using hd (e i) a b
  let c (i : ι) := (q : ZMod p) * (f i q - f i 0)
  have hc : (univ.image c).card ≤ n :=
    card_image_le.trans (card_univ.trans_le hn)
  obtain ⟨m,hm,hm',hphase⟩ := power_return n 2 (Or.inl rfl) η hη (univ.image c) hc
  refine ⟨m*q, Nat.mul_pos hm hq, Nat.mul_le_mul hm' hqmax, ?_⟩
  intro i k u hu
  rw [Nat.cast_mul]
  refine (defect_iteration (f i) q _ (hdef i) m u k).trans ?_
  have hi : phaseErr ((m : ZMod p)^2 * (q : ZMod p) * (f i q - f i 0)) ≤ η := by
    rw [mul_assoc]
    exact (le_maxPhase (univ.image c) m 2 (mem_image_of_mem c (mem_univ i))).trans hphase
  have hu' : (u : ℝ) ≤ N := Nat.cast_le.mpr hu
  have hm' : (m : ℝ) ≤ B := Nat.cast_le.mpr hm'
  have hcoef : (m : ℝ)*m*u ≤ (B : ℝ)*B*N := by gcongr
  calc
    _ ≤ (N : ℝ)*η + (B : ℝ)*B*N*(32/(H : ℝ)) := by
      exact add_le_add ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hu' hη.le))
        (mul_le_mul_of_nonneg_right hcoef (by positivity))
    _ ≤ ε/2 + ε/2 := add_le_add hlin herr
    _ = ε := add_halves ε

end Green9
