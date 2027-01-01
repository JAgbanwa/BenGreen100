import Green9.ManyLagsCore

/-!
# Amplification from many good lags

Density at least 1/K suffices to find a short step whose chord is
smaller by a factor of the interval length, up to a polynomial in K.
-/
namespace Green9
open Finset

theorem many_lags {p : ℕ} [NeZero p] {K R L : ℝ} {N : ℕ} (a : ZMod p)
    (hK : 2 ≤ K) (hL : 1 ≤ L) (hR : K^10 * L ≤ R) (hN : K^10 ≤ (N:ℝ))
    (h : (N:ℝ) ≤ K * (((range N).filter
      (fun j : ℕ => R * phaseErr ((j:ZMod p)*a) ≤ L)).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ K^10 ∧ (N:ℝ)*R*phaseErr ((q:ZMod p)*a) ≤ K^10 * L := by
  let S := (range N).filter (fun j : ℕ => R * phaseErr ((j:ZMod p)*a) ≤ L)
  let J := ⌈3*K⌉₊
  have hK₀ : 0 < K := by linarith
  have hL₀ : 0 < L := by linarith
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hN₀ : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hJ₁ : 3*K ≤ (J:ℝ) := Nat.le_ceil _
  have hJ₂ : (J:ℝ) ≤ 4*K := by
    have hu : (J:ℝ) < 3*K + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hpoly : 112*K^2 ≤ K^10 := by
    have hp : (2:ℝ)^8 ≤ K^8 := by gcongr
    have hp' : (112:ℝ) ≤ K^8 := by norm_num at hp; linarith
    calc
      _ ≤ K^8*K^2 := by gcongr
      _ = _ := by ring
  have hscale : 14*(J:ℝ) ≤ K^10 := by
    apply le_trans _ hpoly
    nlinarith
  have hJ : (J:ℝ) ≤ K^10 := by linarith
  have hJN : J ≤ N := by exact_mod_cast hJ.trans hN
  have hc : 2*N < J*S.card := by
    have h' : (N:ℝ) ≤ K * S.card := h
    have h'' : 2*(N:ℝ) < J*(S.card:ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hJ₁ (Nat.cast_nonneg S.card)
      linarith
    exact_mod_cast h''
  have hsmall : (J:ℝ)*(7*(L/R)) ≤ 1/2 := by
    rw [← mul_div_assoc,← mul_div_assoc]
    apply (div_le_iff₀ hR₀).mpr
    linarith [mul_le_mul_of_nonneg_right hscale hL₀.le]
  have hgood : ∀ t ∈ S, phaseErr ((t:ZMod p)*a) ≤ L/R := by
    intro t ht
    rw [le_div_iff₀ hR₀,mul_comm]
    exact (mem_filter.mp ht).2
  obtain ⟨q,hq,hqJ,hq'⟩ :=
    amplify_lags (S := S) (τ := L/R) a (filter_subset _ _) hc hJN (by positivity) hsmall hgood
  refine ⟨q,hq,(show (q:ℝ) ≤ J by exact_mod_cast hqJ).trans hJ,?_⟩
  have hcst : (J:ℝ)*J*7 ≤ K^10 := by
    calc
      _ ≤ (4*K)*(4*K)*7 := by gcongr
      _ = 112*K^2 := by ring
      _ ≤ _ := hpoly
  calc
    _ = ((N:ℝ)*phaseErr ((q:ZMod p)*a))*R := by ring
    _ ≤ ((J:ℝ)*J*7*(L/R))*R := by gcongr
    _ = (J:ℝ)*J*7*L := by rw [mul_assoc,div_mul_cancel₀ _ hR₀.ne']
    _ ≤ _ := by gcongr

end Green9
