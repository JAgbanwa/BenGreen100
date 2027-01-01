import Green9.Subdivision
import Green9.FromPartition

/-!
# Simultaneous frequency control on a parent progression

Apply Dirichlet subdivision in the parameter interval to the frequencies
multiplied by the parent step, and transport the exact partition through
the injective parametrization of the parent.
-/

namespace Green9
open Finset

/-- Subdivide any parent of positive step into progressions of a common
step, with each prescribed frequency varying by at most 2L/H turns
from its value at the first point of the child. -/
theorem subdivideParent {a q l L m p H : ℕ} (r : Fin m → ℕ)
    (hq : 0 < q) (hp : 0 < p) (hH : 0 < H) (hL : 0 < L)
    (hsize : H^m * L ≤ l) :
    ∃ (s n : ℕ) (u d : Fin n → ℕ), 1 ≤ s ∧ s ≤ H^m ∧
      (∀ i, L ≤ d i ∧ d i ≤ 2*L ∧
        progression (u i) (q*s) (d i) ⊆ progression a q l) ∧
      (∀ x : ℕ, x ∈ progression a q l → ∃! i, x ∈ progression (u i) (q*s) (d i)) ∧
      ∀ i j x, x ∈ progression (u i) (q*s) (d i) → ∃ z : ℤ,
        |((x : ℤ) - u i) * (r j : ℤ) - z * (p : ℤ)| * (H : ℤ) ≤ 2 * L * (p : ℤ) := by
  obtain ⟨s, n, u, d, hs, hsu, hc, hcover, hfreq⟩ :=
    subdivideFrequencies (fun j => q * r j) hp hH hL hsize
  let φ (k : ℕ) := a + (k-1)*q
  have hstart (i : Fin n) : 1 ≤ u i := by
    have hu : u i ∈ progression (u i) s (d i) :=
      mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hL.trans_le (hc i).1⟩, by simp⟩
    exact (mem_Icc.mp ((hc i).2.2 hu)).1
  have hmap (i : Fin n) (x : ℕ) :
      x ∈ progression (φ (u i)) (q*s) (d i) ↔
        ∃ k ∈ progression (u i) s (d i), φ k = x := by
    have he (t : ℕ) : φ (u i + (t-1)*s) = φ (u i) + (t-1)*(q*s) := by
      unfold φ
      rw [show u i + (t-1)*s - 1 = u i - 1 + (t-1)*s by have := hstart i; omega]
      ring
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact ⟨_, mem_image.mpr ⟨t, ht, rfl⟩, he t⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
      exact mem_image.mpr ⟨t, ht, (he t).symm⟩
  refine ⟨s, n, fun i => φ (u i), d, hs, hsu, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hc i).1, (hc i).2.1, ?_⟩
    intro x hx
    obtain ⟨k, hk, he⟩ := (hmap i x).mp hx
    exact mem_image.mpr ⟨k, (hc i).2.2 hk, he⟩
  · intro x hx
    obtain ⟨k, hk, he⟩ := mem_image.mp hx
    obtain ⟨i, hi, huniq⟩ := hcover k hk
    refine ⟨i, (hmap i x).mpr ⟨k, hi, he⟩, ?_⟩
    intro j hj
    obtain ⟨v, hv, he'⟩ := (hmap j x).mp hj
    have hn : v-1 = k-1 :=
      Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel (he'.trans he.symm))
    have hv₁ := (mem_Icc.mp ((hc j).2.2 hv)).1
    have hk₁ := (mem_Icc.mp hk).1
    have hvk : v = k := by omega
    exact huniq j (hvk ▸ hv)
  · intro i j x hx
    obtain ⟨k, hk, rfl⟩ := (hmap i x).mp hx
    obtain ⟨z, hz⟩ := hfreq i j k hk
    have hk₁ := (mem_Icc.mp ((hc i).2.2 hk)).1
    have he : (((φ k : ℕ) : ℤ) - φ (u i)) * (r j : ℤ) =
        ((k : ℤ) - u i) * ((q * r j : ℕ) : ℤ) := by
      unfold φ
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk₁, Nat.cast_sub (hstart i)]
      ring
    exact ⟨z, by rw [he]; exact hz⟩

end Green9
