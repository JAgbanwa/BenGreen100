import Green9.DefectIteration

/-!
# Multiples of a short chord and collisions of translates

Before a phase can wrap around, multiplying its argument amplifies
the chord length by at least half the multiplier. A dense set of
good lags supplies a small multiple of any short step with small chord.
-/

namespace Green9
open Finset
variable {p : ℕ} [NeZero p]

theorem phaseErr_mul_lower (x : ZMod p) (m : ℕ)
    (h : (m:ℝ) * phaseErr x ≤ 1/2) :
    (m:ℝ) * phaseErr x ≤ 2 * phaseErr ((m:ZMod p) * x) := by
  let e (z : ZMod p) := ZMod.stdAddChar z - 1
  have he : 0 ≤ phaseErr x := norm_nonneg _
  have bound : ‖(m:ℂ)*e x - e ((m:ZMod p)*x)‖ ≤ (m:ℝ)*phaseErr x/2 := by
    induction m with
    | zero => simp [e]
    | succ n ih =>
      have hn : (n:ℝ) * phaseErr x ≤ 1/2 := by
        rw [Nat.cast_succ,add_mul] at h
        linarith
      have step : ((n+1:ℕ):ℂ)*e x - e (((n+1:ℕ):ZMod p)*x) =
          ((n:ℂ)*e x - e ((n:ZMod p)*x)) - e ((n:ZMod p)*x)*e x := by
        unfold e
        rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
          AddChar.map_add_eq_mul]
        ring
      rw [step]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,Nat.cast_succ]
      have hmul := mul_le_mul_of_nonneg_right ((phaseErr_nat_mul n x).trans hn) he
      change ‖(n:ℂ)*e x - e ((n:ZMod p)*x)‖ +
        phaseErr ((n:ZMod p)*x)*phaseErr x ≤ _
      linarith [ih hn]
  have hsub := (norm_sub_norm_le ((m:ℂ)*e x) (e ((m:ZMod p)*x))).trans bound
  rw [norm_mul,Complex.norm_natCast] at hsub
  change (m:ℝ)*phaseErr x - phaseErr ((m:ZMod p)*x) ≤ _ at hsub
  linarith

theorem lag_of_translates {J N : ℕ} {S : Finset ℕ} {τ : ℝ} (a : ZMod p)
    (hS : S ⊆ range N) (hc : 2*N < J*S.card)
    (hgood : ∀ t ∈ S, phaseErr ((t:ZMod p)*a) ≤ τ) (b : ℕ) (hb : J*b ≤ N) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ J ∧ phaseErr (((k*b:ℕ):ZMod p)*a) ≤ 2*τ := by
  let f (z : ℕ × ℕ) := z.2 + z.1*b
  have hmap : ∀ z ∈ range J ×ˢ S, f z ∈ range (2*N) := by
    intro z hz
    obtain ⟨hj,ht⟩ := mem_product.mp hz
    have hu := (Nat.mul_le_mul_right b (mem_range.mp hj).le).trans hb
    have hv := mem_range.mp (hS ht)
    exact mem_range.mpr (by unfold f; omega)
  have hc' : (range (2*N)).card < (range J ×ˢ S).card := by
    simpa only [card_product,card_range] using hc
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc' hmap
  have hxy : x.1 ≠ y.1 := by
    intro heq
    unfold f at he
    rw [heq] at he
    exact hne (Prod.ext heq (Nat.add_right_cancel he))
  obtain ⟨i,hi,j,hj,hij,hf⟩ : ∃ i ∈ range J ×ˢ S, ∃ j ∈ range J ×ˢ S,
      i.1 < j.1 ∧ f i = f j := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,hx,y,hy,h,he⟩
    · exact ⟨y,hy,x,hx,h,he.symm⟩
  have hj' := mem_range.mp (mem_product.mp hj).1
  refine ⟨j.1-i.1,by omega,by omega,?_⟩
  have hdiff : (j.1-i.1)*b + j.2 = i.2 := by
    unfold f at hf
    have hh := Nat.mul_le_mul_right b hij.le
    rw [Nat.sub_mul]
    omega
  have hcast : (((j.1-i.1)*b:ℕ):ZMod p) + (j.2:ZMod p) = (i.2:ZMod p) := by
    rw [← Nat.cast_add,hdiff]
  rw [eq_sub_of_add_eq hcast,sub_mul]
  exact (phaseErr_sub _ _).trans ((add_le_add (hgood _ (mem_product.mp hi).2)
    (hgood _ (mem_product.mp hj).2)).trans_eq (two_mul _).symm)

/-- If at least one pair of translates collides for each admissible step,
the first short lag already gives a phase of order the inverse length. -/
theorem amplify_lags {J N : ℕ} {S : Finset ℕ} {τ : ℝ} (a : ZMod p)
    (hS : S ⊆ range N) (hc : 2*N < J*S.card) (hJ : J ≤ N)
    (ht : 0 ≤ τ) (hsmall : (J:ℝ)*(7*τ) ≤ 1/2)
    (hgood : ∀ t ∈ S, phaseErr ((t:ZMod p)*a) ≤ τ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ J ∧ (N:ℝ) * phaseErr ((q:ZMod p)*a) ≤ J*(J:ℝ)*7*τ := by
  obtain ⟨q,hq,hqJ,hq'⟩ := lag_of_translates a hS hc hgood 1 (by simpa using hJ)
  rw [Nat.mul_one] at hq'
  let β := phaseErr ((q:ZMod p)*a)
  change β ≤ 2*τ at hq'
  refine ⟨q,hq,hqJ,?_⟩
  by_contra! hfail
  have hb : 0 < β := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hfail)
    (Nat.cast_nonneg _)
  have ht' : 0 < τ := by linarith
  let r := ⌈5*τ / β⌉₊
  have hr₁ : 5*τ ≤ (r:ℝ)*β := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hr₂ : (r:ℝ)*β ≤ 7*τ := by
    have hu : (r:ℝ) < 5*τ / β + 1 := Nat.ceil_lt_add_one (by positivity)
    have hv := (lt_div_iff₀ hb).mp (show (r:ℝ) - 1 < 5*τ / β by linarith)
    linarith
  have hrN : J*(r*q) ≤ N := by
    have hqR : (q:ℝ) ≤ J := by exact_mod_cast hqJ
    have hreal : (J:ℝ)*((r:ℝ)*q) ≤ N := by
      apply le_of_mul_le_mul_right _ hb
      calc
        _ = ((J:ℝ)*q)*((r:ℝ)*β) := by ring
        _ ≤ ((J:ℝ)*J)*(7*τ) := by gcongr
        _ = (J:ℝ)*J*7*τ := by ring
        _ ≤ _ := hfail.le
    exact_mod_cast hreal
  obtain ⟨k,hk,hkJ,hk'⟩ := lag_of_translates a hS hc hgood (r*q) hrN
  have hkR : (k:ℝ) ≤ J := by exact_mod_cast hkJ
  have hsize : ((k*r:ℕ):ℝ)*β ≤ 1/2 := by
    rw [Nat.cast_mul,mul_assoc]
    exact (mul_le_mul hkR hr₂ (by positivity) (by positivity)).trans hsmall
  have hlow := phaseErr_mul_lower ((q:ZMod p)*a) (k*r) hsize
  rw [← Nat.mul_assoc,Nat.cast_mul,mul_assoc] at hk'
  have hone : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlarge : 5*τ ≤ ((k*r:ℕ):ℝ)*β := by
    rw [Nat.cast_mul,mul_assoc]
    exact hr₁.trans (le_mul_of_one_le_left (by positivity) hone)
  unfold β at hlarge
  linarith only [ht',hlow,hk',hlarge]

end Green9
