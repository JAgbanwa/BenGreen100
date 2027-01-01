import Green9.ProgressionPartition

/-!
# Exact subdivision at a prescribed step

Transport an interval subdivision through the parent parametrization.
Every parent point is used exactly once, so summing a nonuniform error
over the children incurs no loss.
-/

namespace Green9
open Finset

theorem sum_over_partition {ι : Type} [Fintype ι] {P : Finset ℕ}
    (A : ι → Finset ℕ) (hsub : ∀ i, A i ⊆ P)
    (hcover : ∀ x ∈ P, ∃! i, x ∈ A i) (f : ℕ → ℝ) :
    ∑ i, ∑ x ∈ A i, f x = ∑ x ∈ P, f x := by
  have he (i : ι) : ∑ x ∈ A i, f x = ∑ x ∈ P, if x ∈ A i then f x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i)]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨i,hi,hu⟩ := hcover x hx
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · exact if_pos hi
  · intro j _ hji
    exact if_neg (fun hj => hji (hu j hj))

/-- The prescribed stride multiplier s works simultaneously for every
real-valued error function on the parent. -/
theorem step_partition {a q ℓ s m : ℕ}
    (hq : 0 < q) (hs : 0 < s) (hm : 0 < m) (hsize : s*m ≤ ℓ) :
    ∃ (n : ℕ) (u d : Fin n → ℕ),
      (∀ i, m ≤ d i ∧ d i ≤ 2*m ∧ progression (u i) (q*s) (d i) ⊆ progression a q ℓ) ∧
      (∀ x ∈ progression a q ℓ, ∃! i, x ∈ progression (u i) (q*s) (d i)) ∧
      ∀ f : ℕ → ℝ, ∑ i, ∑ x ∈ progression (u i) (q*s) (d i), f x =
        ∑ x ∈ progression a q ℓ, f x := by
  obtain ⟨n,u,d,hc,hcover⟩ := subdivide hs hm hsize
  let φ (k : ℕ) := a + (k-1)*q
  have hstart (i : Fin n) : 1 ≤ u i := by
    have hu : u i ∈ progression (u i) s (d i) :=
      mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hm.trans_le (hc i).1⟩, by simp⟩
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
  have hsub (i : Fin n) : m ≤ d i ∧ d i ≤ 2*m ∧
      progression (φ (u i)) (q*s) (d i) ⊆ progression a q ℓ := by
    refine ⟨(hc i).1, (hc i).2.1, ?_⟩
    intro x hx
    obtain ⟨k, hk, he⟩ := (hmap i x).mp hx
    exact mem_image.mpr ⟨k, (hc i).2.2 hk, he⟩
  have hcov (x : ℕ) (hx : x ∈ progression a q ℓ) :
      ∃! i, x ∈ progression (φ (u i)) (q*s) (d i) := by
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
  exact ⟨n,fun i => φ (u i),d,hsub,hcov,
    sum_over_partition _ (fun i => (hsub i).2.2) hcov⟩

end Green9
