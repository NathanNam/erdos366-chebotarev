import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open InnerProductSpace Module Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {N : ℕ} {C : Type} [Fintype C]
  (r : Fin N → EuclideanSpace ℂ C)

/-- The residual in Gram–Schmidt realizes the infimum over all earlier rows. -/
theorem logResidual (i : Fin N) :
    Metric.infDist (r i) (Submodule.span ℂ {z | ∃ j, j < i ∧ z = r j} :
      Set (EuclideanSpace ℂ C)) = ‖gramSchmidt ℂ r i‖ := by
  let V := Submodule.span ℂ (r '' Set.Iio i)
  have he : {z | ∃ j, j < i ∧ z = r j} = r '' Set.Iio i := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, eq_comm (a := z)]
  have hm : r i - gramSchmidt ℂ r i ∈ V := by
    unfold V
    rw [← span_gramSchmidt_Iio, gramSchmidt_def ℂ r i, sub_sub_cancel]
    simp_rw [Submodule.starProjection_singleton]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, mem_Iio.mp hj, rfl⟩)
  have ho : ∀ w ∈ V, inner ℂ (gramSchmidt ℂ r i) w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,hj,rfl⟩ := hw
      exact gramSchmidt_inv_triangular ℂ r hj
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
    | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]
  have h := (V.norm_eq_iInf_iff_inner_eq_zero (u := r i) hm).mpr (by
    rw [sub_sub_cancel]
    exact ho)
  rw [sub_sub_cancel] at h
  rw [he, Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]
  exact h.symm

/-- The diagonal entry of the orthonormal expansion is the residual norm. -/
theorem logDiagonal (h : finrank ℂ (EuclideanSpace ℂ C) = Fintype.card (Fin N))
    (hl : LinearIndependent ℂ r) (i : Fin N) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis h r i) (r i)‖ = ‖gramSchmidt ℂ r i‖ := by
  have hn : ‖gramSchmidt ℂ r i‖ ≠ 0 := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hl)
  have hu : gramSchmidtNormed ℂ r i ≠ 0 :=
    (gramSchmidtNormed_linearIndependent hl).ne_zero i
  have hk : inner ℂ (gramSchmidt ℂ r i) (r i) = (‖gramSchmidt ℂ r i‖ : ℂ) ^ 2 := by
    rw [gramSchmidt_def'' ℂ r i, inner_add_right, inner_self_eq_norm_sq_to_K, inner_sum]
    rw [sum_eq_zero, add_zero]
    · rfl
    intro j hj
    rw [inner_smul_right, gramSchmidt_orthogonal ℂ r (mem_Iio.mp hj).ne',mul_zero]
  rw [gramSchmidtOrthonormalBasis_apply h hu, gramSchmidtNormed,
    inner_smul_left, hk, norm_mul, RCLike.norm_conj, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_norm, RCLike.norm_ofReal, abs_norm, sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Sum over ordered log distances equals log absolute determinant.
A column equivalence allows independent row and coordinate types. -/
theorem logVolume (e : Fin N ≃ C)
    (hn : (Matrix.of fun i j => r i (e j)).det ≠ 0) :
    (∑ i, Real.log (Metric.infDist (r i) (Submodule.span ℂ {z | ∃ j, j < i ∧ z = r j} :
      Set (EuclideanSpace ℂ C)))) = Real.log ‖(Matrix.of fun i j => r i (e j)).det‖ := by
  let a := (EuclideanSpace.basisFun C ℂ).reindex e.symm
  have hd : a.toBasis.det r = (Matrix.of fun i j => r i (e j)).det := by
    rw [Basis.det_apply, ← Matrix.det_transpose (Matrix.of _)]
    congr 1
  have hl := (a.toBasis.is_basis_iff_det (v := r)).mpr
    (isUnit_iff_ne_zero.mpr (hd.symm ▸ hn))
  have h : finrank ℂ (EuclideanSpace ℂ C) = Fintype.card (Fin N) :=
    finrank_eq_card_basis a.toBasis
  let b := gramSchmidtOrthonormalBasis h r
  have hb : a.toBasis.det r = a.toBasis.det b * b.toBasis.det r := by
    rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul]
    exact congrArg Matrix.det (Basis.toMatrix_mul_toMatrix a.toBasis b.toBasis r).symm
  rw [← hd, hb, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis, one_mul,
    gramSchmidtOrthonormalBasis_det, norm_prod]
  simp_rw [logResidual, logDiagonal r h hl.1]
  exact (Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hl.1))).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.logResidual
#print axioms Erdos366.Skeleton.Neutral.logDiagonal
#print axioms Erdos366.Skeleton.Neutral.logVolume
