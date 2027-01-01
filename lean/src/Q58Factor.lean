import Q58Change
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable {G K L : Matrix n n ℂ}

/-- The normalization and inverse in Spectral 4186 follow from the factors at 3452. -/
theorem normalize (gp : G.PosDef) (gu : G = Uᴴ⁻¹ * U⁻¹) :
    IsUnit U ∧ Uᴴ * G * U = 1 ∧ (G.map star)⁻¹ = U.map star * Uᵀ := by
  have hp := gp.isStrictlyPositive.isUnit
  rw [gu] at hp
  have hu : IsUnit U := isUnit_nonsing_inv_iff.mp (isUnit_of_mul_isUnit_right hp)
  have hd := (isUnit_conjTranspose U).mpr hu
  have hm : G * U = Uᴴ⁻¹ := by rw [gu, Matrix.mul_assoc,inv_left hu,mul_one]
  have he : G⁻¹ = U * Uᴴ := Matrix.inv_eq_right_inv (by
    rw [← Matrix.mul_assoc,hm,inv_left hd])
  refine ⟨hu,by rw [Matrix.mul_assoc,hm,inv_right hd],?_⟩
  rw [← conjTranspose_transpose G,gp.isHermitian.eq,← transpose_nonsing_inv,he,
    transpose_mul,conjTranspose_transpose]

theorem node_factors (gp : G.PosDef) (ks : K.IsSymm)
    (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
    (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K) :
    (Uᵀ * K * U).IsSymm ∧ ‖Uᵀ * K * U‖ < 1 ∧
    (L * U)ᴴ * (L * U) = 1 - (Uᵀ * K * U)ᴴ * (Uᵀ * K * U) := by
  obtain ⟨hu,hn,hi⟩ := normalize gp gu
  have he : (L * U)ᴴ * (L * U) = 1 - (Uᵀ * K * U)ᴴ * (Uᵀ * K * U) := by
    rw [conjTranspose_mul L U,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ Lᴴ L,gl,
      mul_sub,sub_mul,hn,hi]
    simp only [conjTranspose_mul,transpose_conjTranspose,Matrix.mul_assoc]
  refine ⟨?_,?_,he⟩
  · simpa only [transpose_transpose] using symmetric_product (T := Uᵀ) ks
  · let C := Uᵀ * K * U
    have hp : IsStrictlyPositive (1 - Cᴴ * C) := by
      rw [show C = Uᵀ * K * U from rfl,← he,conjTranspose_mul,← Matrix.mul_assoc,
        Matrix.mul_assoc Uᴴ Lᴴ L, gl, ← star_eq_conjTranspose U]
      exact hu.isStrictlyPositive_star_left_conjugate_iff.mpr pd.isStrictlyPositive
    rw [← l2_opNorm_conjTranspose, ← strict_defect,conjTranspose_conjTranspose]
    exact hp

end
end Erdos366.Change
