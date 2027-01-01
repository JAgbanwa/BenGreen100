import Green9.Basic

/-!
The cyclic five-term progression count on sets in a short interval.

All representatives in the interval are small enough that the three
midpoint identities lift to natural numbers. The lifted progression may
run in either direction. For the lower bound we count a rectangle of
starts and nonnegative steps, including zero.
-/

namespace Green9

private lemma indicator_sum {p : ℕ} [NeZero p] {A : Finset ℕ}
    (hA : ∀ a ∈ A, a < p) :
    (∑ x : ZMod p, indicator p A x) = (A.card : ℝ) := by
  let c : ℕ → ZMod p := fun a => (a : ZMod p)
  have hc : ∀ a ∈ A, (c a).val = a :=
    fun a ha => ZMod.val_natCast_of_lt (hA a ha)
  have hinj : Set.InjOn c ↑A := by
    intro a ha b hb heq
    exact (hc a ha).symm.trans ((congrArg ZMod.val heq).trans (hc b hb))
  have hs : (Finset.univ.filter fun x : ZMod p => x.val ∈ A) = A.image c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨a, ha, rfl⟩
      rwa [hc a ha]
  unfold indicator
  rw [← Finset.sum_filter, hs, Finset.sum_const, Finset.card_image_of_injOn hinj]
  simp

private lemma ascending_constant {A : Finset ℕ} (hf : APFree A)
    {a b c d e : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hab : a ≤ b)
    (h₁ : a + c = b + b) (h₂ : b + d = c + c) (h₃ : c + e = d + d) :
    a = b := by
  have hz : b - a = 0 := by
    apply hf a
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · simpa using ha
    · rw [show a + 1 * (b - a) = b by omega]
      exact hb
    · rw [show a + 2 * (b - a) = c by omega]
      exact hc
    · rw [show a + 3 * (b - a) = d by omega]
      exact hd
    · rw [show a + 4 * (b - a) = e by omega]
      exact he
  omega

private lemma step_zero {N p : ℕ} [NeZero p] {A : Finset ℕ}
    (hp : 8 * N < p) (hA : A ⊆ Finset.Icc 1 N) (hf : APFree A)
    {x d : ZMod p}
    (h₀ : x.val ∈ A) (h₁ : (x + d).val ∈ A) (h₂ : (x + 2*d).val ∈ A)
    (h₃ : (x + 3*d).val ∈ A) (h₄ : (x + 4*d).val ∈ A) : d = 0 := by
  have lift : ∀ {a b c : ZMod p}, a.val ∈ A → b.val ∈ A → c.val ∈ A →
      a + c = b + b → a.val + c.val = b.val + b.val := by
    intro a b c ha hb hc h
    have hua := (Finset.mem_Icc.mp (hA ha)).2
    have hub := (Finset.mem_Icc.mp (hA hb)).2
    have huc := (Finset.mem_Icc.mp (hA hc)).2
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_add_of_lt (show a.val + c.val < p by omega),
      ZMod.val_add_of_lt (show b.val + b.val < p by omega)] at h'
  have e₁ := lift h₀ h₁ h₂ (by ring)
  have e₂ := lift h₁ h₂ h₃ (by ring)
  have e₃ := lift h₂ h₃ h₄ (by ring)
  have heq : x.val = (x + d).val := by
    rcases le_total x.val (x + d).val with h | h
    · exact ascending_constant hf h₀ h₁ h₂ h₃ h₄ h e₁ e₂ e₃
    · have hrev := ascending_constant hf h₄ h₃ h₂ h₁ h₀
        (by omega) (by omega) (by omega) (by omega)
      omega
  have hx : x = x + d := by
    simpa only [ZMod.natCast_zmod_val] using
      congrArg (fun n : ℕ => (n : ZMod p)) heq
  exact add_left_cancel (show x + d = x + 0 by rw [add_zero, ← hx])

/-- An AP-free set inside the interval contributes exactly its diagonal. -/
theorem free_count {N p : ℕ} [NeZero p] {A : Finset ℕ}
    (hN : 2 ≤ N) (hp : 8 * N < p) (hA : A ⊆ Finset.Icc 1 N) (hf : APFree A) :
    count p (indicator p A) = (A.card : ℝ) := by
  have hsmall : ∀ a ∈ A, a < p := by
    intro a ha
    have h := (Finset.mem_Icc.mp (hA ha)).2
    omega
  rw [← indicator_sum hsmall]
  unfold count
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · by_cases hx : x.val ∈ A <;> simp [indicator, hx]
  · intro d _ hd
    by_contra ht
    simp only [mul_eq_zero, not_or] at ht
    have mem : ∀ z : ZMod p, indicator p A z ≠ 0 → z.val ∈ A := by
      intro z hz
      by_contra hn
      exact hz (by simp [indicator, hn])
    exact hd (step_zero hp hA hf (mem x ht.1.1.1.1) (mem (x + d) ht.1.1.1.2)
      (mem (x + 2*d) ht.1.1.2) (mem (x + 3*d) ht.1.2) (mem (x + 4*d) ht.2))
  · simp

private lemma indicator_nonneg {p : ℕ} [NeZero p] (A : Finset ℕ) (x : ZMod p) :
    0 ≤ indicator p A x := by
  unfold indicator
  split <;> norm_num

/-- Count all starts in [1,m] and steps in [0,m), with m the ceiling of N/8. -/
theorem interval_count {N p : ℕ} [NeZero p] (hN : 2 ≤ N) (hp : 8 * N < p) :
    (N : ℝ)^2 / 64 ≤ count p (indicator p (Finset.Icc 1 N)) := by
  let m := (N + 7) / 8
  let X := Finset.Icc 1 m
  let D := Finset.range m
  have hm : N ≤ 8*m := by unfold m; omega
  have hbound : 5*m ≤ N + 4 := by unfold m; omega
  have hX : ∀ x ∈ X, x < p := by
    intro x hx
    have h := (Finset.mem_Icc.mp hx).2
    omega
  have hD : ∀ d ∈ D, d < p := by
    intro d hd
    have h := Finset.mem_range.mp hd
    omega
  calc
    (N : ℝ)^2 / 64 ≤ (m : ℝ) * (m : ℝ) := by
      have hm' : (N : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hm
      nlinarith [mul_self_le_mul_self (show (0 : ℝ) ≤ N by positivity) hm']
    _ = (∑ x : ZMod p, indicator p X x) * (∑ d : ZMod p, indicator p D d) := by
      rw [indicator_sum hX, indicator_sum hD]
      simp [X, D]
    _ = ∑ x : ZMod p, ∑ d : ZMod p, indicator p X x * indicator p D d := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ count p (indicator p (Finset.Icc 1 N)) := by
      unfold count
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun d _ => ?_
      by_cases good : x.val ∈ X ∧ d.val ∈ D
      · obtain ⟨hx, hd⟩ := good
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
        have hd' := Finset.mem_range.mp hd
        have hit (i : ℕ) (hi : i ≤ 4) :
            indicator p (Finset.Icc 1 N) (x + (i : ZMod p)*d) = 1 := by
          have hmuld := Nat.mul_le_mul_right d.val hi
          have hu : x.val + i * d.val ≤ N := by omega
          have he : x + (i : ZMod p)*d = ((x.val + i*d.val : ℕ) : ZMod p) := by
            simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
          rw [he, indicator, ZMod.val_natCast_of_lt (by omega), if_pos]
          exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
        have h₀ := hit 0 (by decide)
        have h₁ := hit 1 (by decide)
        have h₂ := hit 2 (by decide)
        have h₃ := hit 3 (by decide)
        have h₄ := hit 4 (by decide)
        norm_num at h₀ h₁ h₂ h₃ h₄
        have hix : indicator p X x = 1 := if_pos hx
        have hid : indicator p D d = 1 := if_pos hd
        rw [hix, hid, h₀, h₁, h₂, h₃, h₄]
        norm_num
      · have hz : indicator p X x * indicator p D d = 0 := by
          by_cases hx : x.val ∈ X
          · have hd : d.val ∉ D := fun h => good ⟨hx, h⟩
            simp [indicator, hd]
          · simp [indicator, hx]
        rw [hz]
        repeat' first | apply mul_nonneg | apply indicator_nonneg

end Green9
