import Green9.ShiftMean
import Green9.WindowError

/-!
# Averaging on smaller translated boxes

Outside the large box the approximating term is zero. Inside, it may
be deleted on a marked set. Each initial index has at most one preimage
for a fixed translation, so the cost of the marks does not increase.
-/
namespace Green9
open Finset
open scoped BigOperators
noncomputable section

def window (D : ℕ) (f : ℕ → ℕ → ℝ) :=
  𝔼 z : Fin D × Fin D, f z.1.val z.2.val

def clipped (D m n : ℕ) (f : ℕ → ℕ → ℝ) :=
  𝔼 z : Fin D × Fin D,
    if z.1.val+m < D ∧ z.2.val+n < D then f z.1.val z.2.val else 0

theorem window_approx (F G g : ℕ → ℕ → ℝ) (D m n : ℕ) (hD : 0 < D)
    (hf : ∀ i j, |F i j| ≤ 1) (hg : ∀ i j, 0 ≤ g i j) (δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ i j, i+m < D → j+n < D → |F (i+m) (j+n) - G i j| ≤ δ + g (i+m) (j+n)) :
    |window D F - clipped D m n G| ≤ 3*((m:ℝ)+n)/D + δ + window D g := by
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  let V := 𝔼 z : Fin D × Fin D, F (z.1.val+m) (z.2.val+n)
  let ext (i j : ℕ) : ℝ := if i+m < D ∧ j+n < D then 0 else 1
  let marks (i j : ℕ) : ℝ := if i+m < D ∧ j+n < D then g (i+m) (j+n) else 0
  have hav : |V - clipped D m n G| ≤ δ + window D marks + window D ext := by
    unfold V clipped window
    rw [← expect_sub_distrib, ← Fintype.expect_const (ι := Fin D × Fin D) δ,
      ← expect_add_distrib, ← expect_add_distrib]
    apply (abs_expect_le _ _).trans
    apply expect_le_expect
    intro z _
    unfold marks ext
    split
    · rename_i h
      rw [add_zero]
      exact he _ _ h.1 h.2
    · rw [sub_zero,add_zero]
      exact (hf _ _).trans (le_add_of_nonneg_left hd)
  have hmk : window D marks ≤ window D g := cut_mean_nonneg_le D g m n hD hg
  have hout : window D ext ≤ ((m:ℝ)+n)/D := outside_mean D m n hD
  have hshift : |window D F - V| ≤ 2*((m:ℝ)+n)/D := shift_mean_pair F D m n hD hf
  apply (abs_sub_le (window D F) V (clipped D m n G)).trans
  simp only [div_eq_mul_inv] at hshift hout ⊢
  linarith

theorem window_subboxes (F g : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ → ℝ)
    (D s N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hf : ∀ i j, |F i j| ≤ 1) (hg : ∀ i j, 0 ≤ g i j) (δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ v w, v < N → w < N → ∀ i j, i+s*v < D → j+s*w < D →
      |F (i+s*v) (j+s*w) - G v w i j| ≤ δ + g (i+s*v) (j+s*w)) :
    |window D F - window N (fun v w => clipped D (s*v) (s*w) (G v w))| ≤
      6*s*(N:ℝ)/D + δ + window D g := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  conv_lhs =>
    rw [← Fintype.expect_const (ι := Fin N × Fin N) (window D F)]
    arg 1
    arg 2
    unfold window
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply expect_le univ_nonempty
  intro z _
  apply (window_approx F _ g D _ _ hD hf hg _ hd (he z.1.val z.2.val z.1.isLt z.2.isLt)).trans
  have h₁ : (z.1.val:ℝ) ≤ N := by exact_mod_cast z.1.isLt.le
  have h₂ : (z.2.val:ℝ) ≤ N := by exact_mod_cast z.2.isLt.le
  push_cast
  have hb : 3*((s:ℝ)*z.1.val+s*z.2.val) ≤ 6*s*(N:ℝ) := by
    nlinarith
  gcongr

end
end Green9
