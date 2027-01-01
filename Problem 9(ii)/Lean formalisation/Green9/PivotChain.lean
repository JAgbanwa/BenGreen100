import Green9.PivotDescent

/-!
# A descent of length at most the dimension

Use one common height R throughout. A missed return of length R^12 T
must supply a small integer frequency with a good rational approximation.
Each such miss removes a row. The resolution is never changed.
-/
namespace Green9
open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]

def MissRelation (ι : Type) [Fintype ι] (p : ℕ) [NeZero p] (K R d : ℕ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ x : ι → ZMod p,
    (∀ j ∈ range N, ∃ i, 1/(K:ℝ) < phaseErr (((j+1:ℕ):ZMod p)^d*x i)) →
    ∃ (u : ι → ℤ) (b : ℕ), (∀ i, |u i| ≤ (K:ℤ)^20) ∧ pairing u x ≠ 0 ∧
      1 ≤ b ∧ b ≤ R ∧ (N:ℝ)^d * phaseErr ((b:ZMod p) * pairing u x) ≤ R

theorem pivot_chain {K R d : ℕ} (hK : 1 ≤ K) (hn : Fintype.card ι ≤ K)
    (hR : K ≤ R) (hr : K^(21 * Fintype.card ι) ≤ R) (hd : 1 ≤ d) (hd' : d ≤ 3)
    (hmiss : MissRelation ι p K R d)
    (m : ℕ) (A : Matrix ι ι ℤ) (a : ι → ZMod p)
    (ha : SmallRows K A) (hne : A.det ≠ 0) (hm : (activeRows A a).card ≤ m) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ R^(14*(m+1)) ∧ ∀ i,
      phaseErr ((t:ZMod p)^d * a i) ≤ ((m:ℝ)+1)/K := by
  induction m using Nat.strong_induction_on generalizing A a with
  | h m ih =>
  let T := R^(14*m)
  let N := R^12*T
  have hrp : 0 < R := hK.trans hR
  have hN : 1 ≤ N := by unfold N T; exact Nat.succ_le_of_lt (by positivity)
  have heq : R^(14*(m+1)) = R^14*T := by
    unfold T
    rw [← pow_add]
    congr 1
    omega
  by_cases hit : ∃ j ∈ range N, ∀ i,
      phaseErr (((j+1:ℕ):ZMod p)^d * dilated A d a i) ≤ 1/(K:ℝ)
  · obtain ⟨j,hj,h⟩ := hit
    have hu := (ha.det hn).trans hr
    refine ⟨(j+1)*A.det.natAbs^2,
      Nat.mul_pos (Nat.succ_pos _) (pow_pos (Int.natAbs_pos.mpr hne) _),?_,?_⟩
    · rw [heq]
      apply (Nat.mul_le_mul (Nat.succ_le_of_lt (mem_range.mp hj))
        (Nat.pow_le_pow_left hu 2)).trans
      unfold N
      exact le_of_eq (by ring)
    · intro i
      rw [Nat.cast_mul,mul_pow,mul_assoc]
      exact (h i).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  push_neg at hit
  obtain ⟨u,b,hu,hne',hb,hb',hgood⟩ := hmiss N hN (dilated A d a) hit
  obtain ⟨B,y,q,hb₁,hb₂,hdec,hq,hq',hlift⟩ :=
    pivot_descent hK hn hR hr hd hd' A a ha hne u hu hne' b hb hb' hgood
  let k := (activeRows B y).card
  have hk : k < m := hdec.trans_le hm
  obtain ⟨t,ht,ht',he⟩ := ih k hk B y hb₁ hb₂ le_rfl
  have hT : t ≤ T := ht'.trans
    (Nat.pow_le_pow_right hrp (Nat.mul_le_mul_left 14 (Nat.succ_le_of_lt hk)))
  refine ⟨q*t,Nat.mul_pos hq ht,?_,?_⟩
  · rw [heq]
    exact Nat.mul_le_mul (hq'.trans (Nat.pow_le_pow_right hrp (by decide))) hT
  · intro i
    apply (hlift t hT i).trans
    apply (add_le_add (he i) le_rfl).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by
      have hh : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m from hk)
      linarith) (Nat.cast_nonneg _)

end Green9
