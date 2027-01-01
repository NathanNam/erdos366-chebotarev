import Q58Relations
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

omit [DecidableEq n] in
/-- Polarized cancellation, without a norm assumption. -/
theorem cancel_cross :
    (U - B * C) * (U - B * C)ᴴ - (B - U * Cᴴ) * (B - U * Cᴴ)ᴴ =
      (U * Uᴴ - (U * Cᴴ) * (U * Cᴴ)ᴴ) - (B * Bᴴ - (B * C) * (B * C)ᴴ) := by
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose]
  noncomm_ring

theorem unit_defect (ht : Tᴴ * T = 1 - Cᴴ * C) (hu : U * Tᴴ = 1) :
    U * Uᴴ - (U * Cᴴ) * (U * Cᴴ)ᴴ = 1 := by
  calc
    _ = U * (1 - Cᴴ * C) * Uᴴ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
      noncomm_ring
    _ = (U * Tᴴ) * (U * Tᴴ)ᴴ := by
      rw [← ht,conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu,conjTranspose_one,one_mul]

theorem image_factor (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C) :
    B * Bᴴ - (B * C) * (B * C)ᴴ = (B * Tᵀ) * (B * Tᵀ)ᴴ := by
  rw [conjTranspose_mul B Tᵀ,transpose_conjTranspose,← conjTranspose_transpose,
    Matrix.mul_assoc B Tᵀ,← Matrix.mul_assoc Tᵀ,conjugate_factor cs ht,conjTranspose_mul]
  noncomm_ring

/-- The positive defect is transported by an invertible congruence. -/
theorem defect (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C) (hut : IsUnit T)
    (hj : IsUnit (denom X C)) :
    let A := T * (denom X C)⁻¹
    let Y := squeeze T X C
    1 - Y * Yᴴ = A * (1 - X * Xᴴ) * Aᴴ := by
  intro A Y
  obtain ⟨B,h₁,h₂,h₃⟩ := setup cs ht hut hj
  have hu := inv_left ((isUnit_conjTranspose _).mpr hut)
  have h := cancel_cross (U := Tᴴ⁻¹) (B := B) (C := C)
  rw [h₁,h₂,unit_defect ht hu,image_factor cs ht,← h₃] at h
  refine h.symm.trans ?_
  change A * Aᴴ - A * X * (A * X)ᴴ = _
  rw [conjTranspose_mul A X]
  noncomm_ring

end
end Erdos366.Change
