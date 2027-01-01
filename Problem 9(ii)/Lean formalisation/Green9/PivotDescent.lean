import Green9.PivotCorrection
import Green9.PivotError

/-!
# An effective decrease in the number of active rows

Each step has cost bounded by the same R, raised to an absolute power.
The set of nonzero row evaluations strictly shrinks.
-/
namespace Green9
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]

def activeRows (A : Matrix ι ι ℤ) (a : ι → ZMod p) :=
  univ.filter (fun i => pairing (A i) a ≠ 0)

def dilated (A : Matrix ι ι ℤ) (d : ℕ) (a : ι → ZMod p) (i : ι) :=
  (↑(A.det.natAbs^2) : ZMod p)^d * a i

theorem pivot_descent {K R T d : ℕ} (hK : 1 ≤ K) (hn : Fintype.card ι ≤ K)
    (hR : K ≤ R) (hr : K^(21 * Fintype.card ι) ≤ R)
    (hd : 1 ≤ d) (hd' : d ≤ 3)
    (A : Matrix ι ι ℤ) (a : ι → ZMod p) (ha : SmallRows K A) (hne : A.det ≠ 0)
    (u : ι → ℤ) (hu : ∀ i, |u i| ≤ (K:ℤ)^20)
    (hnz : pairing u (dilated A d a) ≠ 0)
    (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ R)
    (hphase : ((↑(R^12*T) : ℝ))^d *
      phaseErr ((b:ZMod p) * pairing u (dilated A d a)) ≤ R) :
    ∃ (B : Matrix ι ι ℤ) (y : ι → ZMod p) (q : ℕ), SmallRows K B ∧ B.det ≠ 0 ∧
      (activeRows B y).card < (activeRows A a).card ∧
      1 ≤ q ∧ q ≤ R^5 ∧
      ∀ t : ℕ, t ≤ T → ∀ i,
        phaseErr ((↑(q*t):ZMod p)^d * a i) ≤ phaseErr ((t:ZMod p)^d * y i) + 1/(K:ℝ) := by
  obtain ⟨j,hj,hdet⟩ := find_pivot A u a hd hnz
  let B := A.updateRow j u
  let x := dilated A d a
  let y := projectRow B b d j x
  let q := A.det.natAbs^2 * pivotStep B b
  have hh : SmallRows K B := ha.update j hu
  have hbdet : B.det ≠ 0 := hdet
  have hbj : B j = u := updateRow_self
  refine ⟨B,y,q,hh,hbdet,?_,?_,?_,?_⟩
  · have hjmem : j ∈ activeRows A a := mem_filter.mpr ⟨mem_univ _,hj⟩
    refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem hjmem)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    have hij : i ≠ j := fun he => hi' (project_zero B b d j x hd i (Or.inl he))
    refine mem_erase.mpr ⟨hij,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro hz
    apply hi'
    apply project_zero B b d j x hd i
    right
    have hbi : B i = A i := updateRow_ne hij
    unfold x dilated
    rw [hbi,pairing_scale,hz,mul_zero]
  · unfold q pivotStep
    exact Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr hne) _)
      (Nat.mul_pos hb (pow_pos (Int.natAbs_pos.mpr hbdet) _))
  · have h₁ := (ha.det hn).trans hr
    have h₂ := (hh.det hn).trans hr
    calc
      _ ≤ R^2 * (R * R^2) := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _)
        (Nat.mul_le_mul hb' (Nat.pow_le_pow_left h₂ _))
      _ = _ := by ring
  · intro t ht i
    let e := (correction B b d j i:ZMod p)*((b:ZMod p)*pairing u x)
    have he : (↑(q*t):ZMod p)^d * a i = (t:ZMod p)^d * y i + (t:ZMod p)^d * e := by
      unfold q y projectRow e
      rw [hbj]
      unfold x dilated
      rw [Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow]
      ring
    rw [he]
    exact (phaseErr_add _ _).trans (add_le_add le_rfl
      (pivot_error hK hR hd ht (correction_bound B hh hn hK hr (hK.trans hR) hb' hd' j i)
        hphase))

end Green9
