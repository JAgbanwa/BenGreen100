import Green9.Basic

/-!
# Two growth bounds for progression lengths

A polynomial cost is bounded by S to a fixed power. A length cost is
bounded by (S L) to a power polynomial in S. The exponent in a length
cost is never allowed to depend on L without that uniform bound.
-/
namespace Green9
noncomputable section

structure ScaleInput where
  S : ℝ
  L : ℕ
  hs : 128 ≤ S
  hl : 1 ≤ L

namespace ScaleInput

def base (x : ScaleInput) (b : Bool) : ℝ := if b then x.S * x.L else x.S
def tier (x : ScaleInput) (b : Bool) : ℝ := if b then x.S else 4

theorem hs4 (x : ScaleInput) : 4 ≤ x.S := by linarith [x.hs]
theorem hbase (x : ScaleInput) (b : Bool) : 4 ≤ x.base b := by
  have h := x.hs4
  cases b
  · exact h
  · exact h.trans (le_mul_of_one_le_right (by linarith : 0 ≤ x.S)
      (by exact_mod_cast x.hl : 1 ≤ (x.L:ℝ)))

theorem htier (x : ScaleInput) (b : Bool) : 4 ≤ x.tier b := by
  cases b
  · exact le_rfl
  · exact x.hs4

end ScaleInput

def Cost (b : Bool) (f : ScaleInput → ℝ) : Prop :=
  ∃ k : ℕ, ∀ x : ScaleInput, ∃ d : ℕ, (d:ℝ) ≤ (x.tier b)^k ∧
    0 ≤ f x ∧ f x ≤ (x.base b)^d

abbrev PolyCost := Cost false
abbrev LengthCost := Cost true

namespace Cost
variable {b : Bool} {f g : ScaleInput → ℝ}

theorem mono (hf : Cost b f) (h : ∀ x, 0 ≤ g x ∧ g x ≤ f x) : Cost b g := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,fun x => ?_⟩
  obtain ⟨d,hd,_,hu⟩ := hk x
  exact ⟨d,hd,(h x).1,(h x).2.trans hu⟩

theorem const {c : ℝ} (hc : 0 ≤ c) : Cost b (fun _ => c) := by
  obtain ⟨k,hk⟩ := exists_nat_ge c
  have hh (r : ℝ) (hr : 4 ≤ r) : (k:ℝ) ≤ r^k := by
    have hu : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact hu.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  exact ⟨k,fun x => ⟨k,hh _ (x.htier b),hc,hk.trans (hh _ (x.hbase b))⟩⟩

theorem add (hf : Cost b f) (hg : Cost b g) : Cost b (fun x => f x + g x) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l+1,fun x => ?_⟩
  obtain ⟨d,hd,hf₀,hf'⟩ := hk x
  obtain ⟨e,he,hg₀,hg'⟩ := hl x
  have ht := x.htier b
  have hb := x.hbase b
  have ht1 : 1 ≤ x.tier b := by linarith
  have hb1 : 1 ≤ x.base b := by linarith
  refine ⟨max d e+1,?_,add_nonneg hf₀ hg₀,?_⟩
  · have hh : ((max d e:ℕ):ℝ) ≤ (x.tier b)^(max k l) := by
      rw [Nat.cast_max]
      exact max_le (hd.trans (pow_le_pow_right₀ ht1 (le_max_left _ _)))
        (he.trans (pow_le_pow_right₀ ht1 (le_max_right _ _)))
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    nlinarith only [hh,one_le_pow₀ (n := max k l) ht1,
      mul_le_mul_of_nonneg_left ht (pow_nonneg (by linarith : 0 ≤ x.tier b) (max k l))]
  · have h₁ := hf'.trans (pow_le_pow_right₀ hb1 (le_max_left d e))
    have h₂ := hg'.trans (pow_le_pow_right₀ hb1 (le_max_right d e))
    rw [pow_succ]
    apply (add_le_add h₁ h₂).trans
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)

theorem power (hf : Cost b f) {n : ScaleInput → ℕ} (l : ℕ)
    (hl : ∀ x : ScaleInput, (n x:ℝ) ≤ (x.tier b)^l) :
    Cost b (fun x => f x ^ n x) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k+l,fun x => ?_⟩
  obtain ⟨d,hd,hf₀,hf'⟩ := hk x
  refine ⟨d*n x,?_,pow_nonneg hf₀ _,?_⟩
  · rw [Nat.cast_mul,pow_add]
    exact mul_le_mul hd (hl x) (by positivity)
      (pow_nonneg (by linarith [x.htier b]) _)
  · rw [pow_mul]
    exact pow_le_pow_left₀ hf₀ hf' _

theorem mul (hf : Cost b f) (hg : Cost b g) : Cost b (fun x => f x * g x) := by
  have ha := hf.add hg
  have hs : Cost b (fun x => (f x + g x)^2) := ha.power (n := fun _ => 2) 1
    (by intro x; norm_num; linarith [x.htier b])
  apply hs.mono
  intro x
  obtain ⟨_,_,h₁,_⟩ := hf.choose_spec x
  obtain ⟨_,_,h₂,_⟩ := hg.choose_spec x
  exact ⟨mul_nonneg h₁ h₂,by nlinarith⟩

theorem pow (hf : Cost b f) (n : ℕ) : Cost b (fun x => f x ^ n) := by
  apply hf.power (n := fun _ => n) n
  intro x
  have hu : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact hu.trans (pow_le_pow_left₀ (by norm_num) (by linarith [x.htier b]) _)

theorem ceil (hf : Cost b f) : Cost b (fun x => (⌈f x⌉₊:ℝ)) := by
  apply (hf.add (const zero_le_one)).mono
  intro x
  obtain ⟨_,_,h,_⟩ := hf.choose_spec x
  exact ⟨by positivity,(Nat.ceil_lt_add_one h).le⟩

theorem scale (hf : PolyCost f) : LengthCost f := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,fun x => ?_⟩
  obtain ⟨d,hd,hf₀,hf'⟩ := hk x
  refine ⟨d,hd.trans (pow_le_pow_left₀ (by norm_num) x.hs4 k),hf₀,hf'.trans ?_⟩
  have hs : 0 ≤ x.S := by linarith [x.hs4]
  exact pow_le_pow_left₀ hs
    (le_mul_of_one_le_right hs (by exact_mod_cast x.hl : 1 ≤ (x.L:ℝ))) d

theorem raise (hf : LengthCost f) {n : ScaleInput → ℕ}
    (hn : PolyCost (fun x => (n x:ℝ))) : LengthCost (fun x => f x ^ n x) := by
  obtain ⟨k,hk⟩ := hn
  apply hf.power (4^k)
  intro x
  obtain ⟨d,hd,_,hu⟩ := hk x
  have hh : d ≤ 4^k := by
    change (d:ℝ) ≤ (4:ℝ)^k at hd
    exact_mod_cast hd
  exact hu.trans (pow_le_pow_right₀ (by linarith [x.hs4] : 1 ≤ x.S) hh)

theorem input : PolyCost (fun x => x.S) := by
  refine ⟨0,fun x => ⟨1,by simp,by linarith [x.hs],?_⟩⟩
  simp [ScaleInput.base]

theorem length : LengthCost (fun x => (x.L:ℝ)) := by
  refine ⟨0,fun x => ⟨1,by simp,by positivity,?_⟩⟩
  rw [pow_one]
  exact le_mul_of_one_le_left (Nat.cast_nonneg x.L) (by linarith [x.hs] : 1 ≤ x.S)

end Cost
end
end Green9
