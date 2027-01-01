import Green9.ShortCorrelation
import Green9.LineCorrelation
import Green9.CorrelationSeries

/-!
# A single Fourier series for all short translates

Padding changes the total coefficient bound from one to four. Averaging
over the bases introduces no further dependence on the ambient modulus.
-/

namespace Green9
open Finset
open scoped BigOperators

theorem line_series {p : ℕ} [NeZero p] (G d : ZMod p → ℂ) (r : ZMod p → ZMod p)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hd : ∀ x, ‖d x‖ ≤ 1)
    (q x : ZMod p) (M : ℕ) [NeZero (4*M)] (hM : 0 < M) (δ : ℝ)
    (hf : ∀ b (j : ℕ), j < M → phaseErr (q * (r (b+q*j)-r b)) ≤ δ) :
    ∃ c : ZMod (4*M) → ℂ, (∑ r, ‖c r‖) ≤ 4 ∧
      ∀ t : ℕ, t < 2*M → ‖lineMean G d r (x+q*t) - series c t‖ ≤ (t:ℝ)*δ := by
  obtain ⟨A,B,hA,hB,he⟩ := line_correlation G d r hg hd q x M hM δ hf
  choose U V hU hV hpad using fun b => pad_correlation M hM (A b) (B b) (hA b) (hB b)
  obtain ⟨c,hc,hseries⟩ := correlation_series U V hU hV
  refine ⟨fun i => 4*c i,?_,?_⟩
  · simp only [norm_mul, Complex.norm_ofNat, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)).trans_eq (mul_one _)
  · intro t ht
    have hut : series (fun i => 4*c i) t =
        (𝔼 b, 𝔼 j : Fin M, A b (t+j.val) * B b j.val) := by
      calc
        _ = 4 * series c t := by simp only [series, mul_sum, mul_assoc]
        _ = _ := by
          rw [← hseries, mul_expect]
          exact expect_congr rfl fun b _ => (hpad b t ht).symm
    rw [hut]
    exact he t

end Green9
