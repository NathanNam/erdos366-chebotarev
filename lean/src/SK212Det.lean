import SK186Estimate
import SK175Selected

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


omit [IsGalois ℚ E] in
/-- A right inverse over the integers makes the total archimedean
log-volume of the reindexed matrix vanish.  Both determinants have
embedding norm product at least one, and their product is one. -/
theorem unit212 {C : Type} [Fintype C]
    (M : Matrix (Fin (Fintype.card C)) C (𝓞 E)) (hm : Function.Bijective M.mulVec)
    (e : Fin (Fintype.card C) ≃ C) :
    ∑ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ (((M.submatrix id e).det : 𝓞 E) : E)‖ = 0 := by
  obtain ⟨D,hD⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hm.2
  have he := Matrix.submatrix_mul_equiv M D id e id
  rw [hD,Matrix.submatrix_id_id] at he
  have ht := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at ht
  let z := (M.submatrix id e).det
  let w := (D.submatrix e id).det
  have hzw : z * w = 1 := ht
  have hz : z ≠ 0 := detNonzero186 M e hm
  have hw : w ≠ 0 := right_ne_zero_of_mul (hzw.trans_ne one_ne_zero)
  have hn (σ : E →ₐ[ℚ] ℂ) (_ : σ ∈ Finset.univ) : ‖σ (z : E)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (by exact_mod_cast hz))
  have hp : (∏ σ : E →ₐ[ℚ] ℂ, ‖σ (z : E)‖) *
      (∏ σ : E →ₐ[ℚ] ℂ, ‖σ (w : E)‖) = 1 := by
    have h : (z : E) * (w : E) = 1 := by exact_mod_cast hzw
    rw [← Finset.prod_mul_distrib]
    simp only [← norm_mul, ← map_mul, h, map_one, norm_one, Finset.prod_const_one]
  have hq : (∏ σ : E →ₐ[ℚ] ℂ, ‖σ (z : E)‖) = 1 :=
    le_antisymm ((le_mul_of_one_le_right (zero_le_one.trans (normProd186 z hz))
      (normProd186 w hw)).trans_eq hp) (normProd186 z hz)
  rw [← Real.log_prod hn,hq,Real.log_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit212
