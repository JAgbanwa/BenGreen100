import Green9.PhaseCollision
import Green9.RecurrenceChain

/-!
# Uniform recurrence from almost additive steps

The chain length depends only on the accuracy and number of frequencies.
Choose the step bounds before fixing the cyclic group. Two phase vectors
of the chain then share a box, and the difference of the corresponding
indices is a simultaneous return time.
-/

namespace Green9

theorem uniform_hits (d n : ℕ) (hd : 0 < d)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ B : ℕ,
      ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ ∀ x ≤ M, ∀ a ∈ S,
        phaseErr (((↑(x+t) : ZMod p)^d*a) - ((x : ZMod p)^d*a + (t : ZMod p)^d*a)) ≤ δ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {p : ℕ} [NeZero p] (S : Finset (ZMod p)), S.card ≤ n →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ maxPhase S t d ≤ ε := by
  let H := ⌈64 / ε⌉₊ + 16
  have hH : 16 ≤ H := Nat.le_add_left _ _
  have hH' : 0 < H := by omega
  have hbox : 32 / (H : ℝ) ≤ ε / 2 := by
    have hceil : 64 / ε ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    apply (div_le_iff₀ (by positivity : 0 < (H : ℝ))).mpr
    linarith only [(div_le_iff₀ he).mp hceil]
  let K := H^n
  have hK : 0 < K := pow_pos hH' n
  let δ := ε / (4 * (K : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hacc : 2*(K:ℝ)*δ = ε/2 := by
    unfold δ
    field_simp
    ring
  choose F hF using hs δ hδ
  refine ⟨chainBound F K, ?_⟩
  intro p hp S hS
  let f (x : ℕ) (a : ZMod p) := (x : ZMod p)^d * a
  have hzero (a : ZMod p) : f 0 a = 0 := by simp [f, zero_pow hd.ne']
  obtain ⟨v,hv,hchain⟩ := recurrence_chain S f δ hδ.le F hzero (fun M => hF M S hS) K
  have hsize : H^S.card ≤ K := Nat.pow_le_pow_right hH' hS
  obtain ⟨i,j,hij,hj,hclose⟩ := phase_collision S (fun k => f (v k)) hH hsize
  obtain ⟨hvij,herr⟩ := hchain i j hij hj
  refine ⟨v j - v i, by omega, (Nat.sub_le _ _).trans (hv j hj), maxPhase_le S _ _ he.le ?_⟩
  intro a ha
  have h := (phaseErr_add _ _).trans (add_le_add (herr a ha) (hclose a ha))
  rw [sub_add_cancel, hacc] at h
  exact h.trans (by linarith only [hbox])

end Green9
