import Green9.GraphReduction
import Green9.Fibres
import Mathlib.Algebra.Field.ZMod

/-!
# Affine invariance of graph tests

Pulling the support back by a nonzero dilation transforms a row graph by
the additive bijection (x,y) ↦ (d⁻¹x,dy). The translation of the input
only changes the phase of each coefficient.
-/

namespace Green9
noncomputable section
open Finset
open scoped Pointwise BigOperators
variable {p : ℕ} [Fact p.Prime]

private def pullSupport (d : ZMod p) (V : Finset (ZMod p × ZMod p)) :=
  univ.filter (fun z : ZMod p × ZMod p => (d*z.1,d*z.2) ∈ V)

private theorem pullSupport_swap (d : ZMod p) (V : Finset (ZMod p × ZMod p)) :
    swapSet (pullSupport d V) = pullSupport d (swapSet V) := by
  ext ⟨i,j⟩
  simp [swapSet, pullSupport, Prod.exists]

private theorem pull_rows {d : ZMod p} (hd : d ≠ 0) {B τ : ℝ}
    {r : ZMod p → ZMod p → ZMod p} {V : Finset (ZMod p × ZMod p)}
    (h : GoodRows B τ r V) :
    GoodRows B τ (fun i j => d * r (d*i) (d*j)) (pullSupport d V) := by
  intro i
  let F (z : ZMod p × ZMod p) := (d⁻¹*z.1,d*z.2)
  have hinj : Function.Injective F := by
    intro x y he
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hd) (congrArg Prod.fst he))
      (mul_left_cancel₀ hd (congrArg Prod.snd he))
  let R := row r V (d*i)
  have he : row (fun i j => d * r (d*i) (d*j)) (pullSupport d V) i = R.image F := by
    ext ⟨x,y⟩
    simp only [row, pullSupport, R, F, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hx,rfl⟩
      exact ⟨(d*x,r (d*i) (d*x)), ⟨hx,rfl⟩, Prod.ext (inv_mul_cancel_left₀ hd x) rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp only [mul_inv_cancel_left₀ hd]
      exact ⟨hu,congrArg (d * ·) hv⟩
  have hc : degree (pullSupport d V) i = degree V (d*i) := by
    rw [← row_degree (fun i j => d * r (d*i) (d*j)), he,
      card_image_of_injective _ hinj]
    exact row_degree r V (d*i)
  rw [hc,he]
  refine ⟨(h (d*i)).1, le_trans ?_ (h (d*i)).2⟩
  have hs : R.image F + R.image F ⊆ (R+R).image F := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u+v,add_mem_add hu hv,by ext <;> simp [F, mul_add]⟩
  exact Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)

/-- Graph tests remain graph tests with the same bounds after an invertible
affine change of variables. -/
theorem GraphTest.affine {S : ℝ} {T : ZMod p → ℝ} (h : GraphTest S T)
    (a d : ZMod p) (hd : d ≠ 0) : GraphTest S (fun x => T (a+d*x)) := by
  obtain ⟨f,r,c,V,hf,hc,hr,hs,rfl⟩ := h
  refine ⟨fun x => f (a+d*x), fun i j => d * r (d*i) (d*j),
    fun i j => c (d*i) (d*j) * ZMod.stdAddChar (a*r (d*i) (d*j)),
    pullSupport d V, fun x => hf _, ?_, pull_rows hd hr, ?_, ?_⟩
  · intro i j
    rw [norm_mul, AddChar.norm_apply, mul_one]
    exact hc _ _
  · rw [pullSupport_swap]
    simpa only [flip] using (pull_rows (r := flip r) (V := swapSet V) hd hs)
  · let e : ZMod p ≃ ZMod p := ⟨fun x => d*x, fun x => d⁻¹*x,
      inv_mul_cancel_left₀ hd, mul_inv_cancel_left₀ hd⟩
    have he (x) : e x = d*x := rfl
    funext x
    symm
    unfold graphAverage
    apply Fintype.expect_equiv e
    intro i
    apply Fintype.expect_equiv e
    intro j
    simp only [he, mask, pullSupport, mem_filter, mem_univ, true_and, mul_add, add_assoc]
    by_cases hij : (d*i,d*j) ∈ V
    · simp only [if_pos hij]
      rw [mul_assoc (c _ _), ← AddChar.map_add_eq_mul,
        show a*r (d*i) (d*j) + x*(d*r (d*i) (d*j)) =
          (a+d*x)*r (d*i) (d*j) by ring]
    · simp [hij]

end
end Green9
