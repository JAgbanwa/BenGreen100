import Green9.Basic

/-!
# Records and density on subprogressions

The search for a record is over a finite set of pairs consisting of an
interval length and a progression-free subset. The second part pulls back
an intersection along the parametrization of an arithmetic progression.
-/

namespace Green9

private noncomputable def candidates (N : ℕ) : Finset (ℕ × Finset ℕ) := by
  classical
  exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N).powerset).filter
    (fun z => z.2 ⊆ Finset.Icc 1 z.1 ∧ APFree z.2)

private theorem mem_candidates {N m : ℕ} {B : Finset ℕ} :
    (m, B) ∈ candidates N ↔
      1 ≤ m ∧ m ≤ N ∧ B ⊆ Finset.Icc 1 m ∧ APFree B := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨⟨hm, hmN⟩, _⟩, hB, hfree⟩
    exact ⟨hm, hmN, hB, hfree⟩
  · rintro ⟨hm, hmN, hB, hfree⟩
    refine ⟨⟨⟨hm, hmN⟩, ?_⟩, hB, hfree⟩
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hB hx)
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans hmN⟩

/-- Attain the largest weight among all lengths through a given cutoff. -/
private theorem max_candidate (c : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ n : ℕ, ∃ A : Finset ℕ, 1 ≤ n ∧ n ≤ N ∧ A ⊆ Finset.Icc 1 n ∧ APFree A ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ N → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 m → APFree B →
        weight c m B ≤ weight c n A := by
  classical
  have he : APFree ∅ := by
    intro a d ha
    have hzero := ha 0 (by decide)
    simp at hzero
  have hne : (candidates N).Nonempty :=
    ⟨(1, ∅), mem_candidates.mpr ⟨le_rfl, hN, Finset.empty_subset _, he⟩⟩
  obtain ⟨⟨n, A⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (candidates N) (fun z => weight c z.1 z.2) hne
  obtain ⟨hn, hnN, hA, hf⟩ := mem_candidates.mp hmem
  refine ⟨n, A, hn, hnN, hA, hf, ?_⟩
  intro m hm hmN B hB hfree
  exact hmax (m, B) (mem_candidates.mpr ⟨hm, hmN, hB, hfree⟩)

/-- If the weights are unbounded, records of weight at least one occur
beyond every prescribed length. -/
theorem arbitrarily_large_records {c : ℝ}
    (h : ∀ C : ℝ, ∃ N : ℕ, 2 ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ APFree A ∧ C < weight c N A)
    (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ ∃ A : Finset ℕ, IsRecord c N A ∧ 1 ≤ weight c N A := by
  obtain ⟨m, B, _, _, _, _, hsmall⟩ := max_candidate c (M + 2) (by omega)
  obtain ⟨n, hn, E, hE, hfree, hbig⟩ := h (max 1 (weight c m B))
  obtain ⟨N, A, hN, hNn, hA, hfA, hmax⟩ := max_candidate c n (by omega)
  have hw := hbig.trans_le (hmax n (by omega) le_rfl E hE hfree)
  have hlt : M + 2 < N := by
    by_contra! hle
    exact (not_lt_of_ge (hsmall N hN hle A hA hfA)) ((le_max_right _ _).trans_lt hw)
  refine ⟨N, by omega, by omega, A, ⟨hA, hfA, ?_⟩, (le_max_left _ _).trans hw.le⟩
  intro k hk hkN
  exact hmax k hk (hkN.trans hNn)

/-- The progression with first term a, step d and length m. -/
def progression (a d m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).image (fun t => a + (t - 1) * d)

/-- Positions along the progression whose values are in A. -/
def pullback (A : Finset ℕ) (a d m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun t => a + (t - 1) * d ∈ A)

theorem pullback_subset (A : Finset ℕ) (a d m : ℕ) :
    pullback A a d m ⊆ Finset.Icc 1 m :=
  Finset.filter_subset _ _

theorem pullback_APFree {A : Finset ℕ} (hA : APFree A) {a d m : ℕ} (hd : 0 < d) :
    APFree (pullback A a d m) := by
  intro u e h
  have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp (h 0 (by decide))).1).1
  simp only [zero_mul, Nat.add_zero] at hu
  have he : e * d = 0 := by
    apply hA (a + (u - 1) * d) (e * d)
    intro i hi
    have hmem := (Finset.mem_filter.mp (h i hi)).2
    rw [show u + i * e - 1 = u - 1 + i * e by omega, Nat.add_mul,
      Nat.mul_assoc, ← Nat.add_assoc] at hmem
    exact hmem
  exact (Nat.mul_eq_zero.mp he).resolve_right (Nat.ne_of_gt hd)

private theorem progression_inj {a d m : ℕ} (hd : 0 < d) :
    Set.InjOn (fun t : ℕ => a + (t - 1) * d) (↑(Finset.Icc 1 m) : Set ℕ) := by
  intro x hx y hy hxy
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hy1 := (Finset.mem_Icc.mp hy).1
  have he : x - 1 = y - 1 := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hxy)
  omega

theorem progression_card {a d m : ℕ} (hd : 0 < d) :
    (progression a d m).card = m := by
  unfold progression
  rw [Finset.card_image_of_injOn (progression_inj hd), Nat.card_Icc]
  omega

theorem pullback_card (A : Finset ℕ) {a d m : ℕ} (hd : 0 < d) :
    (pullback A a d m).card = (A ∩ progression a d m).card := by
  have himage : A ∩ progression a d m =
      (pullback A a d m).image (fun t => a + (t - 1) * d) := by
    ext x
    simp only [progression, pullback, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hx, t, ht, rfl⟩
      exact ⟨t, ⟨ht, hx⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hx⟩, rfl⟩
      exact ⟨hx, t, ht, rfl⟩
  rw [himage]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  exact progression_inj (a := a) (m := m) hd (pullback_subset A a d m hx)
    (pullback_subset A a d m hy) h

private theorem log_twice_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < Real.log (2 * (m : ℝ)) := by
  apply Real.log_pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- The record inequality on the pulled-back positions. -/
theorem IsRecord.pullback_weight {c : ℝ} {N : ℕ} {A : Finset ℕ}
    (hA : IsRecord c N A) {a d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (hmN : m ≤ N) :
    weight c m (pullback A a d m) ≤ weight c N A :=
  hA.2.2 m hm hmN _ (pullback_subset A a d m) (pullback_APFree hA.2.1 hd)

/-- Sharp density bound for an intersection with a progression of length m. -/
theorem IsRecord.progression_density {c : ℝ} {N : ℕ} {A : Finset ℕ}
    (hA : IsRecord c N A) {a d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (hmN : m ≤ N) :
    ((A ∩ progression a d m).card : ℝ) / m ≤
      ((A.card : ℝ) / N) * (Real.log (2 * (N : ℝ)) / Real.log (2 * (m : ℝ))) ^ c := by
  have hw := hA.pullback_weight (a := a) hd hm hmN
  unfold weight at hw
  rw [pullback_card A hd] at hw
  rw [Real.div_rpow (log_twice_pos (hm.trans hmN)).le (log_twice_pos hm).le c,
    ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (log_twice_pos hm) c)]
  exact hw

/-- A positive-length record has positive density, by comparison with the
one-point set in the unit interval. -/
theorem IsRecord.density_pos {c : ℝ} {N : ℕ} {A : Finset ℕ}
    (hA : IsRecord c N A) (hN : 1 ≤ N) : 0 < (A.card : ℝ) / N := by
  have hf : APFree {1} := by
    intro a d ha
    have h0 := Finset.mem_singleton.mp (ha 0 (by decide))
    have h1 := Finset.mem_singleton.mp (ha 1 (by decide))
    simp only [zero_mul, Nat.add_zero, one_mul] at h0 h1
    omega
  have hw := hA.2.2 1 le_rfl hN {1} (by simp) hf
  have hpos : 0 < weight c 1 {1} := by
    unfold weight
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (log_twice_pos le_rfl) c)
  exact pos_of_mul_pos_left (hpos.trans_le hw) (Real.rpow_pos_of_pos (log_twice_pos hN) c).le

/-- The normalized average bound from the record argument, for every ordinary
subprogression of the ambient interval. -/
theorem IsRecord.progression_average {c : ℝ} {N : ℕ} {A : Finset ℕ}
    (hA : IsRecord c N A) {a d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    (hP : progression a d m ⊆ Finset.Icc 1 N) :
    (∑ x ∈ progression a d m, if x ∈ A then 1 / ((A.card : ℝ) / N) else 0) /
      ((progression a d m).card : ℝ) ≤
      (Real.log (2 * (N : ℝ)) / Real.log (2 * (m : ℝ))) ^ c := by
  have hmN := Finset.card_le_card hP
  rw [progression_card hd, Nat.card_Icc, Nat.add_sub_cancel] at hmN
  have hfilt : (progression a d m).filter (fun x => x ∈ A) = A ∩ progression a d m := by
    ext x
    simp [and_comm]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, progression_card hd]
  rw [show ((A ∩ progression a d m).card : ℝ) * (1 / ((A.card : ℝ) / N)) / m =
      (((A ∩ progression a d m).card : ℝ) / m) / ((A.card : ℝ) / N) by ring]
  rw [div_le_iff₀ (hA.density_pos (hm.trans hmN)), mul_comm]
  exact hA.progression_density hd hm hmN

/-- A record of weight at least one bounds the reciprocal of its density. -/
theorem IsRecord.inverse_density {c : ℝ} {N : ℕ} {A : Finset ℕ}
    (hA : IsRecord c N A) (hN : 1 ≤ N) (hw : 1 ≤ weight c N A) :
    ((A.card : ℝ) / N)⁻¹ ≤ (Real.log (2 * (N : ℝ))) ^ c :=
  (inv_le_iff_one_le_mul₀' (hA.density_pos hN)).mpr hw

/-- If the logarithmic bound fails, each positive exponent gives records
of weight at least one with no upper bound on the interval length. -/
theorem records_of_failure (h : ¬ Problem9ii) {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ ∃ A : Finset ℕ, IsRecord c N A ∧ 1 ≤ weight c N A := by
  apply arbitrarily_large_records
  intro C
  by_contra! hbounded
  apply h
  refine ⟨c, max C 1, hc, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro N hN A hA hf
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : Real.log N ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hNp (by linarith)
  have hpow := Real.rpow_le_rpow hlog.le hlog2 hc.le
  have hweight := (hbounded N hN A hA hf).trans (le_max_left _ 1)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog c), ← div_le_iff₀ hNp, mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hweight

end Green9
