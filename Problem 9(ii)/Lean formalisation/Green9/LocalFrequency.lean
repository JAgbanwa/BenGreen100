import Green9.LineFlattening
import Green9.Boundary
import Green9.Rescale
import Green9.MixedFlattening

/-!
# Local frequencies on sampled boxes

The first step and the exceptional sets are chosen before the sample.
The second step is allowed to depend on the sampled bases. Its size
bound is independent of the side length of the outer box.
-/
namespace Green9
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def edge (R C : ZMod p → ZMod p → ZMod p) (q : ZMod p) (z : ZMod p × ZMod p)
    (b : Bool) (x : ZMod p) : ZMod p :=
  if b then q * C z.2 (z.1+q*x) else q * R z.1 (z.2+q*x)

def centre (R C : ZMod p → ZMod p → ZMod p) (q : ZMod p) (z : ZMod p × ZMod p)
    (a b : ℕ) : ZMod p :=
  C z.2 (z.1+q*a) + R z.1 (z.2+q*b) - R z.1 z.2

theorem edge_variation (R C : ZMod p → ZMod p → ZMod p) (q : ZMod p)
    (z : ZMod p × ZMod p) (s N : ℕ) (ε δ : ℝ)
    (hδ : (s:ℝ)*δ ≤ ε/3)
    (he : ∀ b k (v : ℕ), v ≤ N →
      phaseErr ((s:ZMod p)*(edge R C q z b (k + (s:ZMod p)*v) - edge R C q z b k)) ≤ ε/3)
    (a b t u : ℕ) (ht : t ≤ N) (hu : u ≤ N)
    (hz : z ∉ boundaryBad R C q (a+s*t) (b+s*u) δ) :
    phaseErr (((s:ZMod p)*q) * (R (z.1+q*↑(a+s*t)) (z.2+q*↑(b+s*u)) -
      centre R C q z a b)) ≤ ε := by
  let y := R (z.1+q*↑(a+s*t)) (z.2+q*↑(b+s*u))
  let err := q * (y - centre R C q z (a+s*t) (b+s*u))
  have herr : phaseErr err ≤ δ :=
    le_of_not_gt fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he₀ := (phaseErr_nat_mul s err).trans
    ((mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)).trans hδ)
  have he₁ := he true a t ht
  have he₂ := he false b u hu
  let d₁ := edge R C q z true (↑a+(s:ZMod p)*t) - edge R C q z true a
  let d₂ := edge R C q z false (↑b+(s:ZMod p)*u) - edge R C q z false b
  have hsum : (s:ZMod p)*q * (y - centre R C q z a b) =
      (s:ZMod p)*err + ((s:ZMod p)*d₁ + (s:ZMod p)*d₂) := by
    simp only [err,d₁,d₂,edge,centre,if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul]
    ring
  change phaseErr ((s:ZMod p)*q * (y - centre R C q z a b)) ≤ ε
  rw [hsum]
  exact (phaseErr_add _ _).trans ((add_le_add he₀ ((phaseErr_add _ _).trans
      (add_le_add he₁ he₂))).trans (by linarith))

/-- A fixed list of bad bases for each map and displacement. The value
of θ can depend on the offset of the smaller box. -/
def LocalFrequencies {ι : Type} (R : ι → ZMod p → ZMod p → ZMod p)
    (q : ZMod p) (L K B D N : ℕ) (ε : ℝ) : Prop :=
  ∃ E : ι → ℕ → ℕ → Finset (ZMod p × ZMod p),
    (∀ i t u, t ≤ D → u ≤ D → L * (E i t u).card ≤ 894*p^2) ∧
    ∀ z : Fin K → ZMod p × ZMod p, ∃ s : ℕ, 1 ≤ s ∧ s ≤ B ∧
      ∀ i j (a b : ℕ), ∃ θ : ZMod p, ∀ t u : ℕ, t ≤ N → u ≤ N →
        a+s*t ≤ D → b+s*u ≤ D → z j ∉ E i (a+s*t) (b+s*u) →
        phaseErr (((s:ZMod p)*q) * (R i ((z j).1 + q*↑(a+s*t)) ((z j).2 + q*↑(b+s*u)) -
          θ)) ≤ ε

set_option maxHeartbeats 650000 in
theorem local_frequencies (M L n K N : ℕ) (hM : 0 < M) (hL : 3*884 < L)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ D : ℕ, ∃ Q : ℕ, ∀ {p : ℕ} [Fact p.Prime], Q < p →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ n →
      ∀ (A : ι → ZMod p → Finset (ZMod p)) (R C : ι → ZMod p → ZMod p → ZMod p),
      (∀ i, Lines M (R i)) → (∀ i, Lines M (C i)) →
      (∀ i, AgreeOn (A i) (R i) (C i)) →
      (∀ i, L * (∑ h, (univ \ A i h).card) ≤ 10*p^2) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ LocalFrequencies R q L K B D N ε := by
  obtain ⟨B,hB⟩ := line_flattening M (n*(K*2)) N (ε/3) (by positivity)
  obtain ⟨δ,hδ,hd⟩ := error_share (by positivity : 0 < ε/3) (Nat.cast_nonneg B)
  refine ⟨B,fun D => ?_⟩
  obtain ⟨Q,hQ⟩ := mixed_flattening M L n D hM hL δ hδ
  refine ⟨Q,?_⟩
  intro p hp hlarge ι hι hn A R C hR hC hag hm
  obtain ⟨q,hq,hq',hf⟩ := hQ hn A R C hR hC hag hm
  have hq₀ : (q:ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hq'.trans_lt hlarge), ZMod.val_zero] at this
    omega
  refine ⟨q,hq,hq',fun i t u => boundaryBad (R i) (C i) q t u δ,
    fun i t u ht hu => boundary_bad (A i) (R i) (C i) q t u L δ (hag i) (hm i) (hf i t u ht hu),?_⟩
  intro z
  let I := ι × Fin K × Bool
  have hsize : Fintype.card I ≤ n*(K*2) := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ hn
  let f (i : I) := edge (R i.1) (C i.1) q (z i.2.1) i.2.2
  have hline (i) : (graphFourfold (f i)).card ≤ M*p := by
    obtain ⟨a,j,b⟩ := i
    obtain ⟨h₁,h₂⟩ := boundary_control (R a) (C a) (hR a) (hC a) (z j).1 (z j).2 _ hq₀
    cases b
    · exact h₁
    · exact h₂
  obtain ⟨s,hs,hs',hv⟩ := hB hsize f hline
  have he' : (s:ℝ)*δ ≤ ε/3 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs' : (s:ℝ) ≤ B) hδ.le).trans hd
  refine ⟨s,hs,hs',?_⟩
  intro i j a b
  refine ⟨centre (R i) (C i) q (z j) a b,?_⟩
  intro t u ht hu _ _ hz
  exact edge_variation (R i) (C i) q (z j) s N ε δ he' (fun b => hv (i,j,b)) a b t u ht hu hz

end
end Green9
