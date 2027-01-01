import Green9.SimultaneousStep

/-!
# A chain of almost additive steps

At each stage the next step works uniformly up to the bound for the
previous points. Applying the step estimate at the last point and at
its difference from each earlier point costs two more errors.
-/

namespace Green9

def chainBound (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chainBound F n + F (chainBound F n)

theorem recurrence_chain {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (f : ℕ → ZMod p → ZMod p) (δ : ℝ) (hd : 0 ≤ δ) (F : ℕ → ℕ)
    (h0 : ∀ a, f 0 a = 0)
    (hs : ∀ M : ℕ, ∃ t : ℕ, 1 ≤ t ∧ t ≤ F M ∧ ∀ x ≤ M, ∀ a ∈ S,
      phaseErr (f (x+t) a - (f x a + f t a)) ≤ δ)
    (K : ℕ) :
    ∃ v : ℕ → ℕ, (∀ i ≤ K, v i ≤ chainBound F K) ∧
      ∀ i j : ℕ, i < j → j ≤ K → v i < v j ∧ ∀ a ∈ S,
        phaseErr (f (v j - v i) a - (f (v j) a - f (v i) a)) ≤ 2*(K:ℝ)*δ := by
  induction K with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => Nat.zero_le _, fun i j hij hj => by omega⟩
  | succ K ih =>
    obtain ⟨v, hv, he⟩ := ih
    obtain ⟨t, ht, htF, hstep⟩ := hs (chainBound F K)
    let w (i : ℕ) := if i ≤ K then v i else v K + t
    have hold (i : ℕ) (hi : i ≤ K) : w i = v i := if_pos hi
    have hlast : w (K+1) = v K + t := if_neg (by omega)
    have hmax := hv K le_rfl
    refine ⟨w, ?_, ?_⟩
    · intro i hi
      rw [chainBound]
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · rw [hlast]
        exact Nat.add_le_add hmax htF
      · rw [hold i (by omega)]
        exact (hv i (by omega)).trans (Nat.le_add_right _ _)
    intro i j hij hj
    have hi : i ≤ K := by omega
    rw [hold i hi]
    by_cases hj' : j ≤ K
    · rw [hold j hj']
      obtain ⟨hij', he'⟩ := he i j hij hj'
      refine ⟨hij', fun a ha => (he' a ha).trans ?_⟩
      rw [Nat.cast_succ]
      linarith
    have hjlast : j = K+1 := by omega
    rw [hjlast, hlast]
    have hiv : v i ≤ v K := by
      rcases hi.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (he i K h le_rfl).1.le
    refine ⟨by omega, ?_⟩
    intro a ha
    have hprev : phaseErr (f (v K - v i) a - (f (v K) a - f (v i) a)) ≤ 2*(K:ℝ)*δ := by
      rcases hi.eq_or_lt with rfl | h
      · rw [Nat.sub_self, h0, sub_self, sub_self, phaseErr_zero]
        positivity
      · exact (he i K h le_rfl).2 a ha
    have hdiff := hstep (v K - v i) ((Nat.sub_le _ _).trans hmax) a ha
    have hend := hstep (v K) hmax a ha
    have hsplit : f (v K + t - v i) a - (f (v K + t) a - f (v i) a) =
        (f (v K - v i) a - (f (v K) a - f (v i) a)) +
        ((f (v K - v i + t) a - (f (v K - v i) a + f t a)) -
          (f (v K + t) a - (f (v K) a + f t a))) := by
      rw [show v K + t - v i = v K - v i + t by omega]
      abel
    rw [hsplit]
    have hadd := (phaseErr_sub _ _).trans (add_le_add hdiff hend)
    refine (phaseErr_add _ _).trans ((add_le_add hprev hadd).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

end Green9
