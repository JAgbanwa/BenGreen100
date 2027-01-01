import Green9.Records

/-!
# Exact subdivision and simultaneous Dirichlet approximation

The interval subdivision has no leftover points. The approximation
lemma uses integer errors, so it incurs no rounding of real phases.
-/

namespace Green9
open Finset

private def Part (u N q L : ℕ) : Prop :=
  ∃ (n : ℕ) (a m : Fin n → ℕ),
    (∀ i, L ≤ m i ∧ m i ≤ 2*L ∧ progression (a i) q (m i) ⊆ Icc (u+1) (u+N)) ∧
    ∀ x : ℕ, x ∈ Icc (u+1) (u+N) → ∃! i, x ∈ progression (a i) q (m i)

/-- A strip of size between qL and 2qL splits into the q residue classes. -/
private theorem shortStrip (u : ℕ) {N q L : ℕ} (hq : 0 < q) (hl : 0 < L)
    (hsize : q*L ≤ N) (hupper : N ≤ 2*(q*L)) : Part u N q L := by
  let a (i : Fin q) := u+1+i.val
  let m (i : Fin q) := (N-1-i.val)/q+1
  have hn : q ≤ N := (Nat.le_mul_of_pos_right q hl).trans hsize
  have hmem {i : Fin q} {x : ℕ} (hx : x ∈ progression (a i) q (m i)) :
      x ∈ Icc (u+1) (u+N) ∧ (x-(u+1))%q = i.val := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hu := (mem_Icc.mp ht).2
    unfold m at hu
    have hj : (t-1)*q ≤ N-1-i.val := (Nat.le_div_iff_mul_le hq).mp (Nat.sub_le_iff_le_add.mpr hu)
    dsimp [a]
    constructor
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [show u + 1 + i.val + (t - 1) * q - (u + 1) = i.val + (t - 1)*q by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  refine ⟨q, a, m, ?_, ?_⟩
  · intro i
    have hlow : L - 1 ≤ (N-1-i.val)/q := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [Nat.sub_mul, one_mul, Nat.mul_comm L q]
      omega
    have hhigh : (N-1-i.val)/q < 2*L := by
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      rw [Nat.mul_assoc, Nat.mul_comm L q]
      omega
    refine ⟨by unfold m; omega, by unfold m; omega, ?_⟩
    exact fun _ hx => (hmem hx).1
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hx
    let y := x-(u+1)
    let i : Fin q := ⟨y%q, Nat.mod_lt _ hq⟩
    have hy : y + 1 ≤ N := by unfold y; omega
    have hdiv : i.val + (y/q)*q = y := by
      rw [Nat.mul_comm]
      exact Nat.mod_add_div y q
    refine ⟨i, ?_, ?_⟩
    · apply mem_image.mpr
      refine ⟨y/q+1, mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩, ?_⟩
      · unfold m
        exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le hq).mpr (by omega)) 1
      · rw [Nat.add_sub_cancel]
        unfold a
        unfold y at *
        omega
    · intro j hj
      exact Fin.ext (hmem hj).2.symm

private theorem joinStrip {M N q L : ℕ} (hleft : Part 0 M q L)
    (hright : Part M N q L) : Part 0 (M + N) q L := by
  obtain ⟨n, a, m, ha, hl⟩ := hleft
  obtain ⟨k, b, d, hb, hr⟩ := hright
  let e := (Fintype.equivFin (Fin n ⊕ Fin k)).symm
  let A : Fin n ⊕ Fin k → ℕ := Sum.elim a b
  let D : Fin n ⊕ Fin k → ℕ := Sum.elim m d
  have meml (i : Fin n) (x : ℕ) (hx : x ∈ progression (a i) q (m i)) :=
    mem_Icc.mp ((ha i).2.2 hx)
  have memr (i : Fin k) (x : ℕ) (hx : x ∈ progression (b i) q (d i)) :=
    mem_Icc.mp ((hb i).2.2 hx)
  refine ⟨_, fun i => A (e i), fun i => D (e i), ?_, ?_⟩
  · intro i
    dsimp only
    cases e i with
    | inl j =>
      refine ⟨(ha j).1, (ha j).2.1, ?_⟩
      intro x hx
      have hh := meml j x hx
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    | inr j =>
      refine ⟨(hb j).1, (hb j).2.1, ?_⟩
      intro x hx
      have hh := memr j x hx
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hx
    apply (e.existsUnique_congr
      (q := fun j => x ∈ progression (A j) q (D j)) (fun _ => Iff.rfl)).mpr
    by_cases h : x ≤ M
    · obtain ⟨i, hi, hu⟩ := hl x (mem_Icc.mpr ⟨by omega, by omega⟩)
      refine ⟨Sum.inl i, hi, ?_⟩
      rintro (j | j) hj
      · exact congrArg Sum.inl (hu j hj)
      · have hh := memr j x hj
        omega
    · obtain ⟨i, hi, hu⟩ := hr x (mem_Icc.mpr ⟨by omega, by omega⟩)
      refine ⟨Sum.inr i, hi, ?_⟩
      rintro (j | j) hj
      · have hh := meml j x hj
        omega
      · exact congrArg Sum.inr (hu j hj)

/-- Partition the entire interval into ordinary progressions of step q,
of lengths between L and 2L. Every point belongs to exactly one cell. -/
theorem subdivide {N q L : ℕ} (hq : 0 < q) (hl : 0 < L) (hsize : q*L ≤ N) :
    ∃ (n : ℕ) (a m : Fin n → ℕ),
      (∀ i, L ≤ m i ∧ m i ≤ 2*L ∧ progression (a i) q (m i) ⊆ Icc 1 N) ∧
      ∀ x : ℕ, x ∈ Icc 1 N → ∃! i, x ∈ progression (a i) q (m i) := by
  suffices Part 0 N q L by simpa only [Part, zero_add] using this
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ 2*(q*L)
    · exact shortStrip 0 hq hl hsize h
    · have hpos : 0 < q*L := Nat.mul_pos hq hl
      have left := ih (N-q*L) (by omega) (by omega)
      have right := shortStrip (N-q*L) hq hl (le_refl (q*L)) (by omega)
      simpa only [Nat.sub_add_cancel hsize] using joinStrip left right

private theorem equalBins {x y p : ℕ} (hp : 0 < p) (h : x/p = y/p) :
    |(x : ℤ) - (y : ℤ)| ≤ (p : ℤ) := by
  have hx := Nat.lt_mul_div_succ x hp
  have hy := Nat.lt_mul_div_succ y hp
  rw [Nat.mul_add, Nat.mul_one, h] at hx
  rw [Nat.mul_add, Nat.mul_one, ← h] at hy
  have h₁ := Nat.mul_div_le x p
  have h₂ := Nat.mul_div_le y p
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem residueDiff {x y r p H : ℕ} (hxy : x < y) (hp : 0 < p)
    (h : ((y*r)%p)*H/p = ((x*r)%p)*H/p) :
    ∃ z : ℤ, |((y-x : ℕ) : ℤ) * (r : ℤ) - z * (p : ℤ)| * (H : ℤ) ≤ p := by
  have hx := Nat.mod_add_div (x*r) p
  have hy := Nat.mod_add_div (y*r) p
  zify at hx hy
  refine ⟨(((y*r)/p : ℕ) : ℤ) - (((x*r)/p : ℕ) : ℤ), ?_⟩
  have he : (((y-x : ℕ) : ℤ) * (r : ℤ) -
      ((((y*r)/p : ℕ) : ℤ) - (((x*r)/p : ℕ) : ℤ)) * (p : ℤ)) * (H : ℤ) =
      ((((y*r)%p)*H : ℕ) : ℤ) - ((((x*r)%p)*H : ℕ) : ℤ) := by
    rw [Nat.cast_sub hxy.le, Nat.cast_mul ((y*r)%p) H, Nat.cast_mul ((x*r)%p) H]
    push_cast
    linear_combination H * hx - H * hy
  have hH : |(H : ℤ)| = H := abs_of_nonneg (by positivity)
  have he' := equalBins hp h
  rw [← he, abs_mul, hH] at he'
  exact he'

/-- Simultaneous Dirichlet approximation, with a positive common multiplier.
The pigeonhole boxes are indexed by `Fin m → Fin H`. -/
theorem simultaneousDirichlet {m p H : ℕ} (r : Fin m → ℕ)
    (hp : 0 < p) (hH : 0 < H) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ H^m ∧ ∀ j, ∃ z : ℤ,
      |(q : ℤ) * (r j : ℤ) - z * (p : ℤ)| * (H : ℤ) ≤ p := by
  let box (k : Fin (H^m + 1)) (j : Fin m) : Fin H :=
    ⟨(k.val * r j % p)*H/p, (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [Nat.mul_comm H p]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hp) hH)⟩
  have hc : Fintype.card (Fin m → Fin H) < Fintype.card (Fin (H^m + 1)) := by
    simp [Fintype.card_fun]
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt box hc
  obtain ⟨s, t, hst, he⟩ : ∃ s t : Fin (H^m + 1), s.val < t.val ∧ box t = box s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, hxy.symm⟩
    · exact ⟨y, x, h, hxy⟩
  refine ⟨t.val-s.val, by omega, by omega, ?_⟩
  intro j
  exact residueDiff hst hp (congrArg Fin.val (congrFun he j))

/-- A common exact partition on which every prescribed frequency varies
by at most `2L/H` of a turn from the value at the first point. -/
theorem subdivideFrequencies {N L m p H : ℕ} (r : Fin m → ℕ)
    (hp : 0 < p) (hH : 0 < H) (hL : 0 < L) (hsize : H^m * L ≤ N) :
    ∃ (q n : ℕ) (a d : Fin n → ℕ), 1 ≤ q ∧ q ≤ H^m ∧
      (∀ i, L ≤ d i ∧ d i ≤ 2*L ∧ progression (a i) q (d i) ⊆ Icc 1 N) ∧
      (∀ x : ℕ, x ∈ Icc 1 N → ∃! i, x ∈ progression (a i) q (d i)) ∧
      ∀ i j x, x ∈ progression (a i) q (d i) → ∃ z : ℤ,
        |((x : ℤ) - a i) * (r j : ℤ) - z * (p : ℤ)| * (H : ℤ) ≤ 2 * L * (p : ℤ) := by
  obtain ⟨q, hq, hu, hfreq⟩ := simultaneousDirichlet r hp hH
  obtain ⟨n, a, d, hcells, hcover⟩ :=
    subdivide hq hL ((Nat.mul_le_mul_right L hu).trans hsize)
  refine ⟨q, n, a, d, hq, hu, hcells, hcover, ?_⟩
  intro i j x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  obtain ⟨z, hz⟩ := hfreq j
  let k := t - 1
  have hk : k ≤ 2*L := (Nat.sub_le _ _).trans ((mem_Icc.mp ht).2.trans (hcells i).2.1)
  refine ⟨(k : ℤ) * z, ?_⟩
  have he : (((a i + (t - 1)*q : ℕ) : ℤ) - a i) * (r j : ℤ) -
      (k : ℤ) * z * p = (k : ℤ) * (q * (r j : ℤ) - z * p) := by
    rw [Nat.cast_add, Nat.cast_mul]
    unfold k
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℤ)), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (k : ℤ))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))

end Green9
