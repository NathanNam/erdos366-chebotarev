import A6Data

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem inv_order {α : Type} [LinearOrder α] (M : Matrix ι ι ℝ)
    (f : ι → α) (hf : Function.Injective f) (hp : ∀ i, 0 < M i i)
    (ht : ∀ i j, f i < f j → M i j = 0) :
    IsUnit M ∧ (∀ i, M⁻¹ i i = (M i i)⁻¹) ∧ (∀ i j, f i < f j → M⁻¹ i j = 0) := by
  let e : ι → αᵒᵈ := fun i => OrderDual.toDual (f i)
  have hb : M.BlockTriangular e := fun {i j} h => ht i j h
  have hu : IsUnit M.det := by
    rw [hb.det, isUnit_iff_ne_zero]
    apply prod_ne_zero_iff.mpr
    intro k hk
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    let : Unique {j // e j = e i} :=
      ⟨⟨⟨i,rfl⟩⟩, fun j => Subtype.ext (hf j.property)⟩
    rw [Matrix.det_unique]
    exact (hp i).ne'
  let := M.invertibleOfIsUnitDet hu
  have hv := Matrix.blockTriangular_inv_of_blockTriangular hb
  refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr hu, ?_, fun _ _ h => hv h⟩
  intro i
  have he := congrArg (fun N : Matrix ι ι ℝ => N i i) (M.mul_nonsing_inv hu)
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at he
  rw [sum_eq_single_of_mem i (mem_univ i)] at he
  · exact eq_inv_of_mul_eq_one_right he
  · intro j _ hji
    rcases lt_or_gt_of_ne (hf.ne hji) with h|h
    · rw [hv (i:=j) (j:=i) h, mul_zero]
    · rw [ht i j h, zero_mul]

theorem inv_upper (M : Matrix ι ι ℝ) (q : ι → ℝ) (hp : ∀ i, 0 < M i i)
    (ht : ∀ i j, q i < q j ∨ (q i = q j ∧ j < i) → M i j = 0) :
    IsUnit M ∧ (∀ i, M⁻¹ i i = (M i i)⁻¹) ∧
    (∀ i j, q i < q j ∨ (q i = q j ∧ j < i) → M⁻¹ i j = 0) := by
  let f := fun i => toLex (q i, OrderDual.toDual i)
  have hf : Function.Injective f := fun _ _ h => congrArg (fun z => (ofLex z).2) h
  have h := inv_order M f hf hp (fun i j e => ht i j (Prod.Lex.lt_iff.mp e))
  exact ⟨h.1, h.2.1, fun i j e => h.2.2 i j (Prod.Lex.lt_iff.mpr e)⟩

theorem unit_lower (M : Matrix ι ι ℝ) (q : ι → ℝ) (hp : ∀ i, 0 < M i i)
    (ht : ∀ i j, q j < q i ∨ (q j = q i ∧ i < j) → M i j = 0) :
    IsUnit M := by
  rw [← Matrix.isUnit_transpose]
  exact (inv_upper Mᵀ q hp (fun i j h => ht j i h)).1

#print axioms inv_order
#print axioms inv_upper
#print axioms unit_lower

end Erdos366.A6.Bands
