import Q58Run
namespace Erdos366.Edge
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Moving X across the inverse only needs strict contraction. -/
theorem transfer_slide (X C : Matrix n n ℂ) (hx : ‖X‖ < 1) (hc : ‖C‖ < 1) :
    (1 + X * C)⁻¹ * X = X * (1 + C * X)⁻¹ := by
  have h : (1 + X * C) * X = X * (1 + C * X) := by
    rw [add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc]
  apply (j_unit hx hc).mul_left_cancel
  rw [← Matrix.mul_assoc, inv_right (j_unit hx hc), one_mul, ← Matrix.mul_assoc,
    h, Matrix.mul_assoc, inv_right (j_unit hc hx), mul_one]

theorem transfer_inverse (X C : Matrix n n ℂ) (v t : n → ℂ)
    (hx : ‖X‖ < 1) (hc : ‖C‖ < 1) :
    (1 + X * C)⁻¹ *ᵥ (v + X *ᵥ t) =
      v + (X * (1 + C * X)⁻¹) *ᵥ (t - C *ᵥ v) := by
  have h : v + X *ᵥ t = (1 + X * C) *ᵥ v + X *ᵥ (t - C *ᵥ v) := by
    rw [add_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
    abel
  rw [h, mulVec_add, mulVec_mulVec, inv_left (j_unit hx hc), one_mulVec,
    mulVec_mulVec, transfer_slide X C hx hc]

/-- Spectral 4362–4372. The first phase matrix remains on the left
of the correction, even at points where that matrix is singular. -/
theorem transfer (U Λ L' D C : Matrix n n ℂ) (s a : n → ℂ)
    (hu : IsUnit U.det) (hx : ‖Λ * D * Λᵀ‖ < 1) (hc : ‖C‖ < 1) :
    let X := Λ * D * Λᵀ
    let B := D * Λᵀ * (1 + C * X)⁻¹
    let h := U⁻¹ *ᵥ a
    let u := (Λ * L') *ᵥ s
    U *ᵥ ((1 + X * C)⁻¹ *ᵥ (u + h + X *ᵥ star h)) =
      a + (U * Λ * L') *ᵥ s + (U * Λ * B) *ᵥ (star h - C *ᵥ (u + h)) := by
  intro X B h u
  have hb : U * (X * (1 + C * X)⁻¹) = U * Λ * B := by
    simp only [X, B, Matrix.mul_assoc]
  have ha : U *ᵥ (u + h) = a + (U * Λ * L') *ᵥ s := by
    rw [mulVec_add, show U *ᵥ h = a from by
      rw [show h = U⁻¹ *ᵥ a from rfl, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec],
      add_comm, Matrix.mul_assoc, ← mulVec_mulVec]
  rw [transfer_inverse X C _ _ hx hc, mulVec_add, ha, mulVec_mulVec, hb]

/-- Complex affine dependence on the transmitted vector. The local
input occurs through an ordinary term and a conjugated term. -/
theorem transfer_coeffs (U Λ L' D C : Matrix n n ℂ) (s a : n → ℂ)
    (hu : IsUnit U.det) (hx : ‖Λ * D * Λᵀ‖ < 1) (hc : ‖C‖ < 1) :
    let X := Λ * D * Λᵀ
    let B := D * Λᵀ * (1 + C * X)⁻¹
    let h := U⁻¹ *ᵥ a
    let u := (Λ * L') *ᵥ s
    U *ᵥ ((1 + X * C)⁻¹ *ᵥ (u + h + X *ᵥ star h)) =
      a + (U * Λ * L' - U * Λ * (B * C) * Λ * L') *ᵥ s +
        (-(U * Λ * B * C * U⁻¹)) *ᵥ a + (U * Λ * B * (U⁻¹).map star) *ᵥ star a := by
  have hstar : star (U⁻¹ *ᵥ a) = (U⁻¹).map star *ᵥ star a := by
    rw [star_mulVec, ← mulVec_transpose, conjTranspose_transpose]
  dsimp only
  rw [transfer U Λ L' D C s a hu hx hc]
  simp only [hstar, mulVec_sub, mulVec_add, neg_mulVec, sub_mulVec,
    ← mulVec_mulVec]
  abel
end
end Erdos366.Edge

