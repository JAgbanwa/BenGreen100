import Green9.Regularity
import Mathlib.NumberTheory.Bertrand

/-!
# An explicit reduction, not a proof of DualRegularity

This file uses a named proposition as an argument to the main implication.
It also gives a precise unconditional obstruction that would
follow from failure of the desired upper bound.
-/
namespace Green9
noncomputable section

/-- Finite obstruction. At some scale at least one family of bounded cube
duals cannot have the required common approximation on long cells. -/
theorem record_obstruction {N p d : ℕ} [Fact p.Prime] {A : Finset ℕ}
    {K c : ℝ} (hK : 128 ≤ K) (hN : 2^40 ≤ N) (hp : 8 * N < p) (hu : p ≤ 16 * N)
    (hc : 0 < c) (hsmall : c ≤ 1/8) (hd : c * (d : ℝ) ≤ 1)
    (hi : (K^d)^c - 1 ≤ tol K / 16) (hsize : K^d ≤ Real.log (2 * (N : ℝ)))
    (hr : IsRecord c N A) (hw : 1 ≤ weight c N A) :
    ∃ J : ℝ, K ≤ J ∧ J^d ≤ Real.log (2 * (N : ℝ)) ∧
      ¬RegularAt N (rescaled N p A) J (J^d) := by
  by_contra! hregular
  let f := rescaled N p A
  let L := Real.log (2 * (N : ℝ))
  have hk : 0 < K := by linarith
  have hk1 : 1 ≤ K := by linarith
  have hn : 2 ≤ N := by omega
  have hl : 1 ≤ L := (one_le_pow₀ hk1).trans hsize
  have hf (x) : |f x| ≤ L^c := by
    rw [abs_of_nonneg (rescaled_nonneg N p A x)]
    exact rescaled_le (by omega) hr hw x
  have models : ∀ J : ℝ, K ≤ J → (∃ x, J < |f x|) → ∃ g, GoodModel f g J := by
    rintro J hj ⟨x, hx⟩
    have hj0 := hk.trans_le hj
    have hbudget := budget_bound hl hd hj0.le (hx.le.trans (hf x))
    exact regular_model hn hp hc hr (hk1.trans hj) hd (hregular J hj hbudget)
  have hstart := regular_interval hn hp hc hr hk1 hi (hregular K le_rfl hsize)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (L^c) (by norm_num : (1:ℝ) < 2)
  have hbound (x) : |f x| ≤ (2:ℝ)^n * K :=
    ((hf x).trans hn'.le).trans (le_mul_of_one_le_right (by positivity) hk1)
  have htransfer := multiscale (p := p) (by omega) hk models n le_rfl hbound hstart
  have hnum : (160:ℝ) / K^4 ≤ 1/32768 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 128^4)
      (pow_le_pow_left₀ (by norm_num) hK 4)).trans ?_
    norm_num
  exact (not_le_of_gt (record_gap hN hp hu hc hsmall hr hw)) (htransfer.trans hnum)

/-- Failure of Problem 9(ii) forces a breakdown of the stated regularity
estimate at every proposed polynomial cost and every starting scale. -/
theorem failure_forces_bad_tests (hfail : ¬Problem9ii) {K : ℝ} (hK : 128 ≤ K)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ (N p : ℕ) (_ : Fact p.Prime), 2^40 ≤ N ∧ 8 * N < p ∧ p ≤ 16 * N ∧
      ∃ (c J : ℝ) (A : Finset ℕ), 0 < c ∧ c * (d : ℝ) ≤ 1 ∧
        K ≤ J ∧ J^d ≤ Real.log (2 * (N : ℝ)) ∧ A ⊆ Finset.Icc 1 N ∧
        1 ≤ weight c N A ∧ Controlled N (rescaled N p A) c ∧ ¬RegularAt N (rescaled N p A) J (J^d) := by
  have ht := tol_pos (show 0 < K by linarith)
  obtain ⟨c,hc,hs,hcd,hi⟩ :=
    choose_exponent hK (show 0 < tol K / 16 by positivity) d hd
  obtain ⟨N,hn,hsize,A,hr,hw⟩ := large_records hK d hc hfail
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (8*N) (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hu : p ≤ 16 * N := by omega
  obtain ⟨J,hj,hb,hnr⟩ := record_obstruction hK hn hlo hu hc hs hcd hi hsize hr hw
  exact ⟨N,p,‹Fact p.Prime›,hn,hlo,hu,c,J,A,hc,hcd,hj,hb,hr.1,hw,
    record_controlled (by omega) hlo hc hr hw,hnr⟩

/-- The outstanding analytic hypothesis is an explicit argument. -/
theorem problem9ii_of_dualRegularity (reg : DualRegularity) : Problem9ii := by
  by_contra hfail
  obtain ⟨K,d,hK,hd,H⟩ := reg
  obtain ⟨N,p,hp,hn,hlo,hhi,c,J,A,hc,hcd,hj,hb,hA,hw,hpr,hbad⟩ :=
    failure_forces_bad_tests hfail hK hd
  letI : Fact p.Prime := hp
  exact hbad (H N p (by omega) hlo hhi J hj hb c _ hc hcd hpr)

theorem r5_bound_of_dualRegularity (reg : DualRegularity) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c :=
  problem9ii_iff_r5.mp (problem9ii_of_dualRegularity reg)

end
end Green9
