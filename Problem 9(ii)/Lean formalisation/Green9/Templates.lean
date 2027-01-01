import Green9.Basic

/-!
# Templates for a family of graph functions

A packing argument selects representatives whose specified graphs have
large overlaps with the other graphs. For two functions agreeing often,
the number of possible offsets everywhere is controlled by the doubling
of their difference graph. The bounds use natural numbers throughout.
-/

namespace Green9
open Finset

section Packing

variable {ι β : Type*} [DecidableEq β]

private lemma count_inside (S T : Finset β) (h : T ⊆ S) :
    (∑ z ∈ S, if z ∈ T then (1 : ℕ) else 0) = T.card := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
  simp

/-- Count a pair of incidences at a common point in the two possible orders. -/
private lemma collision_count (S : Finset β) (A : ι → Finset β) (R : Finset ι)
    (hsub : ∀ i, A i ⊆ S) :
    (∑ z ∈ S, (∑ i ∈ R, if z ∈ A i then (1 : ℕ) else 0)^2) =
      ∑ i ∈ R, ∑ j ∈ R, (A i ∩ A j).card := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← count_inside S (A i ∩ A j) (inter_subset_left.trans (hsub i))]
  apply sum_congr rfl
  intro z _
  by_cases hi : z ∈ A i <;> by_cases hj : z ∈ A j <;> simp [hi, hj]

/-- A separated family has at most 2 C n / L² members. Here C bounds
the size of the union, and each set has size between L and n. -/
private lemma packing_bound [DecidableEq ι] (S : Finset β) (A : ι → Finset β)
    (R : Finset ι) {C n L : ℕ} (hC : S.card ≤ C) (hsub : ∀ i, A i ⊆ S)
    (hmin : ∀ i, L ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ n)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 2*C*(A i ∩ A j).card < L^2) :
    R.card * L^2 ≤ 2*C*n := by
  let t (z : β) := ∑ i ∈ R, if z ∈ A i then (1 : ℕ) else 0
  have lower : R.card * L ≤ ∑ z ∈ S, t z := by
    unfold t
    rw [sum_comm, ← sum_const_nat (f := fun _ : ι => L) (s := R) (fun _ _ => rfl)]
    apply sum_le_sum
    intro i _
    rw [count_inside S (A i) (hsub i)]
    exact hmin i
  have hcs : (∑ z ∈ S, t z)^2 ≤ S.card * ∑ z ∈ S, t z ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) t
  have hmain : (R.card * L)^2 ≤ C * ∑ z ∈ S, t z^2 :=
    (Nat.pow_le_pow_left lower 2).trans (hcs.trans (Nat.mul_le_mul_right _ hC))
  have upper : 2*C * (∑ z ∈ S, t z^2) ≤ R.card * (R.card * L^2 + 2*C*n) := by
    rw [show (∑ z ∈ S, t z^2) = _ from collision_count S A R hsub]
    simp only [mul_sum]
    calc
      _ ≤ ∑ i ∈ R, ∑ j ∈ R, (L^2 + if i = j then 2*C*n else 0) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases he : i = j
        · subst j
          rw [inter_self, if_pos rfl]
          exact (Nat.mul_le_mul_left _ (hmax i)).trans (Nat.le_add_left _ _)
        · rw [if_neg he, Nat.add_zero]
          exact (hsep i hi j hj he).le
      _ = _ := by
        apply sum_const_nat
        intro i hi
        rw [sum_add_distrib, sum_ite_eq, if_pos hi, sum_const_nat (fun _ _ => rfl)]
  have hpair : 2 * (R.card * L)^2 ≤ R.card * (R.card * L^2 + 2*C*n) :=
    (Nat.mul_le_mul_left 2 hmain).trans
      (by rw [← mul_assoc]; exact upper)
  by_cases hz : R.card = 0
  · simp [hz]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    have hsplit : 2 * (R.card * L)^2 =
        R.card * (R.card * L^2) + R.card * (R.card * L^2) := by ring
    rw [hsplit, Nat.mul_add] at hpair
    exact Nat.le_of_add_le_add_left hpair

/-- A maximal separated subfamily covers the original family by overlaps. -/
theorem overlap_cover [Fintype ι] (S : Finset β) (A : ι → Finset β)
    {C n L : ℕ} (hC : S.card ≤ C) (hsub : ∀ i, A i ⊆ S)
    (hmin : ∀ i, L ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ n) :
    ∃ R : Finset ι, R.card * L^2 ≤ 2*C*n ∧
      ∀ i, ∃ j ∈ R, L^2 ≤ 2*C*(A i ∩ A j).card := by
  classical
  let sep (R : Finset ι) := ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 2*C*(A i ∩ A j).card < L^2
  let choices := (univ : Finset ι).powerset.filter sep
  have mem (R : Finset ι) : R ∈ choices ↔ sep R := by simp [choices]
  have hne : choices.Nonempty := ⟨∅, (mem ∅).mpr (by simp [sep])⟩
  obtain ⟨R, hR, hlarge⟩ := exists_max_image choices Finset.card hne
  have hsep := (mem R).mp hR
  refine ⟨R, packing_bound S A R hC hsub hmin hmax hsep, ?_⟩
  intro i
  by_cases hi : i ∈ R
  · refine ⟨i, hi, ?_⟩
    rw [inter_self, sq]
    have hLC := (hmin i).trans ((card_le_card (hsub i)).trans hC)
    exact Nat.mul_le_mul (by omega) (hmin i)
  by_contra! hbad
  have hins : sep (insert i R) := by
    intro a ha b hb hne'
    rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
    · exact (hne' (ha.trans hb.symm)).elim
    · subst a
      exact hbad b hb
    · subst b
      rw [inter_comm]
      exact hbad a ha
    · exact hsep a ha b hb hne'
  have impossible := hlarge _ ((mem _).mpr hins)
  rw [card_insert_of_not_mem hi] at impossible
  omega

end Packing

section Functions

variable {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- The sumset of the full graph of f with itself. -/
def graphDouble (f : G → G) : Finset (G × G) :=
  (univ : Finset (G × G)).image (fun z => (z.1 + z.2, f z.1 + f z.2))

/-- Each distinct height of f gives a disjoint translate of the part of
its graph lying above the zero fibre. -/
theorem graph_offset_bound (f : G → G) :
    (univ.image f).card * (univ.filter fun x => f x = 0).card ≤ (graphDouble f).card := by
  classical
  have hex (y : G) : ∃ t, y ∈ univ.image f → f t = y := by
    by_cases hy : y ∈ univ.image f
    · obtain ⟨t, _, ht⟩ := mem_image.mp hy
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose a ha using hex
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : G × G => (a z.1 + z.2, z.1))
  · rintro ⟨y, x⟩ h
    obtain ⟨hy, hx⟩ := mem_product.mp h
    refine mem_image.mpr ⟨(a y, x), mem_univ _, ?_⟩
    change (a y + x, f (a y) + f x) = (a y + x, y)
    rw [ha y hy, (mem_filter.mp hx).2, add_zero]
  · rintro ⟨y, x⟩ _ ⟨z, t⟩ _ h
    have hy : y = z := congrArg Prod.snd h
    subst z
    have hx : a y + x = a y + t := congrArg Prod.fst h
    rw [add_left_cancel hx]

/-- The heights visible at x when each function has its own specified domain. -/
def activeHeights (F : ι → G → G) (U : ι → Finset G) (x : G) : Finset G :=
  (univ.filter fun i => x ∈ U i).image (fun i => F i x)

private def specifiedGraph (f : G → G) (U : Finset G) : Finset (G × G) :=
  U.image (fun x => (x, f x))

omit [Fintype G] [AddCommGroup G] in
private lemma specified_card (f : G → G) (U : Finset G) :
    (specifiedGraph f U).card = U.card :=
  card_image_of_injective U (fun _ _ h => congrArg Prod.fst h)

private lemma overlap_zero (f g : G → G) (U V : Finset G) :
    (specifiedGraph f U ∩ specifiedGraph g V).card ≤
      (univ.filter fun x => (f - g) x = 0).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hf, hg⟩ := mem_inter.mp hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hf
    obtain ⟨y, _, he⟩ := mem_image.mp hg
    have hxy : y = x := congrArg Prod.fst he
    subst y
    exact mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mpr (congrArg Prod.snd he).symm⟩
  · intro z hz t ht he
    obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_inter.mp hz).1
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_inter.mp ht).1
    change x = y at he
    rw [he]

omit [AddCommGroup G] in
private lemma cover_support (F : ι → G → G) (U : ι → Finset G) {M : ℕ}
    (hM : ∀ x, (activeHeights F U x).card ≤ M) :
    ∃ S : Finset (G × G), S.card ≤ M * Fintype.card G ∧
      ∀ i, specifiedGraph (F i) (U i) ⊆ S := by
  let T (x : G) := ({x} : Finset G) ×ˢ activeHeights F U x
  refine ⟨univ.biUnion T, ?_, ?_⟩
  · calc
      _ ≤ ∑ x, (T x).card := card_biUnion_le
      _ ≤ ∑ _x : G, M := by
        apply sum_le_sum
        intro x _
        simpa [T] using hM x
      _ = M * Fintype.card G := by simp [Nat.mul_comm]
  · intro i z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨x, mem_univ _, mem_product.mpr ⟨mem_singleton_self _, ?_⟩⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

private lemma clear_size {n D L C m : ℕ} (hn : 0 < n) (hD : n ≤ D * L)
    (h : m * L^2 ≤ C * n^2) : m ≤ C * D^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  calc
    m * n^2 ≤ m * (D * L)^2 := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hD 2)
    _ = D^2 * (m * L^2) := by ring
    _ ≤ D^2 * (C * n^2) := Nat.mul_le_mul_left _ h
    _ = C * D^2 * n^2 := by ring

/-- Select templates from the family itself. The specified domains have
density at least 1/D. At most M distinct values occur at each argument
on these domains. B bounds the doubling of every full difference graph.

The resulting bound on the number of offsets holds on the whole group,
including points outside the two specified domains. -/
theorem graph_representatives (F : ι → G → G) (U : ι → Finset G) {D M B : ℕ}
    (hD : 0 < D) (hU : ∀ i, Fintype.card G ≤ D * (U i).card)
    (hM : ∀ x, (activeHeights F U x).card ≤ M)
    (hB : ∀ i j, (graphDouble (F i - F j)).card ≤ B * Fintype.card G) :
    ∃ R : Finset ι, R.card ≤ 2*M*D^2 ∧
      ∀ i, ∃ j ∈ R, (univ.image (F i - F j)).card ≤ 2*M*B*D^2 := by
  let n := Fintype.card G
  let L := (n - 1) / D + 1
  let A (i : ι) := specifiedGraph (F i) (U i)
  have hn : 0 < n := Fintype.card_pos
  have hL : n ≤ D * L := by
    have h := Nat.lt_mul_div_succ (n - 1) hD
    unfold L
    omega
  have hmin (i : ι) : L ≤ (A i).card := by
    unfold A
    rw [specified_card]
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le (Nat.sub_lt hn (by decide)) (hU i)
  have hmax (i : ι) : (A i).card ≤ n := by
    unfold A
    rw [specified_card]
    exact card_le_univ _
  obtain ⟨S, hS, hsub⟩ := cover_support F U hM
  obtain ⟨R, hR, hcover⟩ := overlap_cover S A hS hsub hmin hmax
  refine ⟨R, clear_size hn hL ?_, ?_⟩
  · exact hR.trans_eq (by unfold n; ring)
  · intro i
    obtain ⟨j, hj, hij⟩ := hcover i
    refine ⟨j, hj, clear_size hn hL ?_⟩
    let V := F i - F j
    let Z := univ.filter fun x => V x = 0
    have hzero : (A i ∩ A j).card ≤ Z.card := overlap_zero _ _ _ _
    calc
      (univ.image V).card * L^2 ≤ (univ.image V).card * (2*(M*n) * Z.card) :=
        Nat.mul_le_mul_left _ (hij.trans (Nat.mul_le_mul_left _ hzero))
      _ = 2*(M*n) * ((univ.image V).card * Z.card) := by ring
      _ ≤ 2*(M*n) * (B*n) :=
        Nat.mul_le_mul_left _ ((graph_offset_bound V).trans (hB i j))
      _ = 2*M*B*n^2 := by ring

end Functions

section SignedSums

variable {ι κ G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- Two copies of the graph of f minus two copies. -/
def graphFourfold (f : G → G) : Finset (G × G) :=
  (univ : Finset (G × G × G × G)).image fun z =>
    (z.1 + z.2.1 - (z.2.2.1 + z.2.2.2),
      f z.1 + f z.2.1 - (f z.2.2.1 + f z.2.2.2))

private def fourFiber (f : G → G) (x : G) : Finset G :=
  univ.filter fun y => (x,y) ∈ graphFourfold f

private lemma mem_fourFiber (f : G → G) (x y : G) :
    y ∈ fourFiber f x ↔ ∃ a b c d,
      a + b - (c + d) = x ∧ f a + f b - (f c + f d) = y := by
  simp [fourFiber, graphFourfold, Prod.exists]

private lemma four_count (f : G → G) :
    ∑ x, (fourFiber f x).card = (graphFourfold f).card := by
  rw [← count_inside univ (graphFourfold f) (subset_univ _), Fintype.sum_prod_type]
  simp only [fourFiber, sum_boole, Nat.cast_id]

private lemma difference_fiber (f : G → G) {M : ℕ}
    (hf : (graphFourfold f).card ≤ M * Fintype.card G) (x : G) :
    (univ.image (fun a => f (a + x) - f a)).card ≤ M := by
  let V := univ.image (fun a => f (a + x) - f a)
  have h : (V ×ˢ (univ : Finset G)).card ≤ (graphFourfold f).card := by
    apply card_le_card_of_injOn (fun z : G × G => (x + z.2, z.1 + f z.2 - f 0))
    · rintro ⟨y, t⟩ h
      have hy : y ∈ V := (mem_product.mp h).1
      obtain ⟨a, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(a+x,t,a,0), mem_univ _, ?_⟩
      simp only [Prod.mk.injEq]
      constructor <;> abel
    · rintro ⟨y, t⟩ _ ⟨z, u⟩ _ he
      simp only [Prod.mk.injEq] at he
      have htu := add_left_cancel he.1
      subst u
      rw [add_right_cancel (sub_left_inj.mp he.2)]
  rw [card_product, card_univ] at h
  exact Nat.le_of_mul_le_mul_right (h.trans hf) Fintype.card_pos

/-- Translate one argument of a four-term representation to move its
first coordinate from x to t. The height correction is a first difference. -/
private lemma four_fiber_bound (f : G → G) {M : ℕ}
    (hf : (graphFourfold f).card ≤ M * Fintype.card G) (x : G) :
    (fourFiber f x).card ≤ M^2 := by
  have move (t : G) : (fourFiber f x).card ≤ (fourFiber f t).card * M := by
    let V := univ.image (fun a => f (a + (x-t)) - f a)
    have hsub : fourFiber f x ⊆ ((fourFiber f t) ×ˢ V).image (fun z => z.1 + z.2) := by
      intro y hy
      obtain ⟨a,b,c,d,he, rfl⟩ := (mem_fourFiber f x y).mp hy
      let a' := a - (x-t)
      have ha : a' + (x-t) = a := sub_add_cancel _ _
      have hfirst : a' + b - (c + d) = t := by
        unfold a'
        rw [← he]
        abel
      let z := f a' + f b - (f c + f d)
      have hz : z ∈ fourFiber f t :=
        (mem_fourFiber f t z).mpr ⟨a', b, c, d, hfirst, rfl⟩
      have hv : f a - f a' ∈ V := mem_image.mpr ⟨a', mem_univ _, by rw [ha]⟩
      refine mem_image.mpr ⟨(z, f a - f a'), mem_product.mpr ⟨hz, hv⟩, ?_⟩
      change z + (f a - f a') = _
      unfold z
      abel
    exact (card_le_card hsub).trans (card_image_le.trans (by
      rw [card_product]
      exact Nat.mul_le_mul_left _ (difference_fiber f hf _)))
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
  calc
    (fourFiber f x).card * Fintype.card G = ∑ _t : G, (fourFiber f x).card := by
      simp [Nat.mul_comm]
    _ ≤ ∑ t : G, (fourFiber f t).card * M := sum_le_sum fun t _ => move t
    _ = (graphFourfold f).card * M := by rw [← sum_mul, four_count]
    _ ≤ M * Fintype.card G * M := Nat.mul_le_mul_right _ hf
    _ = M^2 * Fintype.card G := by ring

private lemma four_add (f g : G → G) (x : G) :
    (fourFiber (f + g) x).card ≤ (fourFiber f x).card * (fourFiber g x).card := by
  have hsub : fourFiber (f + g) x ⊆
      ((fourFiber f x) ×ˢ (fourFiber g x)).image (fun z => z.1 + z.2) := by
    intro y hy
    obtain ⟨a,b,c,d,he,rfl⟩ := (mem_fourFiber _ _ _).mp hy
    let u (f : G → G) := f a + f b - (f c + f d)
    have hu (f : G → G) : u f ∈ fourFiber f x :=
      (mem_fourFiber _ _ _).mpr ⟨a,b,c,d,he,rfl⟩
    refine mem_image.mpr ⟨(u f, u g), mem_product.mpr ⟨hu f, hu g⟩, ?_⟩
    simp only [u, Pi.add_apply]
    abel
  rw [← card_product]
  exact (card_le_card hsub).trans card_image_le

private lemma four_neg (f : G → G) (x : G) :
    (fourFiber (-f) x).card ≤ (fourFiber f x).card := by
  apply card_le_card_of_injOn (fun y : G => -y)
  · intro y hy
    obtain ⟨a,b,c,d,he,rfl⟩ := (mem_fourFiber _ _ _).mp hy
    refine (mem_fourFiber _ _ _).mpr ⟨a,b,c,d,he,?_⟩
    simp only [Pi.neg_apply]
    abel
  · exact neg_injective.injOn

private lemma sum_fiber_bound (v : κ → G → G) (sign : κ → Bool) (S : Finset κ)
    {M : ℕ} (hv : ∀ i, (graphFourfold (v i)).card ≤ M * Fintype.card G) (x : G) :
    (fourFiber (∑ i ∈ S, if sign i then -(v i) else v i) x).card ≤ (M^2)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [sum_empty, card_empty, pow_zero]
      have h : fourFiber (0 : G → G) x ⊆ {0} := by
        intro y hy
        obtain ⟨a,b,c,d,_,rfl⟩ := (mem_fourFiber _ _ _).mp hy
        simp
      exact (card_le_card h).trans_eq (card_singleton _)
  | @insert i S hi ih =>
      rw [sum_insert hi, card_insert_of_not_mem hi, pow_succ']
      apply (four_add _ _ _).trans
      apply Nat.mul_le_mul _ ih
      split
      · exact (four_neg _ _).trans (four_fiber_bound _ (hv i) x)
      · exact four_fiber_bound _ (hv i) x

/-- A sum of at most s signed terms, each with a small twofold sum
minus twofold sum of its graph. -/
def SignedGraphSum (s M : ℕ) (f : G → G) : Prop :=
  ∃ k : ℕ, k ≤ s ∧ ∃ v : Fin k → G → G, ∃ sign : Fin k → Bool,
    (∀ i, (graphFourfold (v i)).card ≤ M * Fintype.card G) ∧
    f = ∑ i, if sign i then -(v i) else v i

private lemma signed_fiber {s M : ℕ} {f : G → G} (hM : 0 < M)
    (hf : SignedGraphSum s M f) (x : G) :
    (fourFiber f x).card ≤ M^(2*s) := by
  obtain ⟨k, hk, v, sign, hv, rfl⟩ := hf
  have h := sum_fiber_bound v sign univ hv x
  rw [card_univ, Fintype.card_fin] at h
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_right (by positivity) hk)

private lemma four_bound_of_fibers {f : G → G} {B : ℕ}
    (h : ∀ x, (fourFiber f x).card ≤ B) :
    (graphFourfold f).card ≤ B * Fintype.card G := by
  rw [← four_count]
  exact (sum_le_sum (s := univ) (fun x _ => h x)).trans_eq (by simp [Nat.mul_comm])

private lemma double_le_four (f : G → G) : (graphDouble f).card ≤ (graphFourfold f).card := by
  apply card_le_card_of_injOn (fun z : G × G => z - (0, f 0 + f 0))
  · intro z hz
    obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(a,b,0,0), mem_univ _, ?_⟩
    simp
  · exact sub_left_injective.injOn

/-- Template selection for signed sums. The bound on a representative
controls its full fourfold graph, while the offset bound compares the
original functions everywhere, regardless of the specified domains. -/
theorem signed_sum_templates (F : ι → G → G) (U : ι → Finset G) {D M s : ℕ}
    (hD : 0 < D) (hM : 0 < M) (hF : ∀ i, SignedGraphSum s M (F i))
    (hU : ∀ i, Fintype.card G ≤ D * (U i).card)
    (hmult : ∀ x, (activeHeights F U x).card ≤ M) :
    ∃ R : Finset ι, R.card ≤ 2*M*D^2 ∧
      (∀ j ∈ R, (graphFourfold (F j)).card ≤ M^(2*s) * Fintype.card G) ∧
      ∀ i, ∃ j ∈ R, (univ.image (F i - F j)).card ≤ 2*M*M^(4*s)*D^2 := by
  have hB (i j : ι) : (graphDouble (F i - F j)).card ≤ M^(4*s) * Fintype.card G := by
    apply (double_le_four _).trans
    apply four_bound_of_fibers
    intro x
    rw [sub_eq_add_neg, show 4*s = 2*s + 2*s by omega, pow_add]
    apply (four_add _ _ _).trans
    exact Nat.mul_le_mul (signed_fiber hM (hF i) x)
      ((four_neg _ _).trans (signed_fiber hM (hF j) x))
  obtain ⟨R, hR, hcover⟩ := graph_representatives F U hD hU hmult hB
  exact ⟨R, hR, fun j _ => four_bound_of_fibers (signed_fiber hM (hF j)), hcover⟩

end SignedSums
end Green9
