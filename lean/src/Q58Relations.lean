import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

/-- Denominator and transformations in Spectral 4193–4198. -/
def denom (X C : Matrix n n ℂ) := 1 + X * C

def moved (T X C : Matrix n n ℂ) (W : n → ℂ) :=
  (T * (denom X C)⁻¹) *ᵥ W

def squeeze (T X C : Matrix n n ℂ) :=
  T * (denom X C)⁻¹ * (X + Cᴴ) * (T.map star)⁻¹

theorem inv_left (h : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem inv_right (h : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem inv_unit (h : IsUnit A) : IsUnit A⁻¹ :=
  ⟨⟨A⁻¹,A,inv_left h,inv_right h⟩,rfl⟩

theorem conjugate_factor (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C) :
    Tᵀ * Tᴴᵀ = 1 - C * Cᴴ := by
  rw [← transpose_mul, ht, transpose_sub, transpose_one, transpose_mul,
    cs.eq, cs.conjTranspose.eq]

/-- A = T J⁻¹, U = (T*)⁻¹ and B = AX + UC*. The two linear
identities suffice for the defect and the vector transformation. -/
theorem pair_relations (ht : Tᴴ * T = 1 - Cᴴ * C) (hu : U * Tᴴ = 1)
    (ha : A * (1 + X * C) = T) (hb : B = A * X + U * Cᴴ) :
    U - B * C = A ∧ B - U * Cᴴ = A * X := by
  have h : U * (1 - Cᴴ * C) = T := by rw [← ht,← Matrix.mul_assoc,hu,one_mul]
  rw [mul_sub,mul_one,← Matrix.mul_assoc] at h
  rw [mul_add,mul_one,← Matrix.mul_assoc] at ha
  rw [hb,add_mul]
  constructor
  · rw [add_comm (A * X * C),← sub_sub,h,← ha,add_sub_cancel_right]
  exact add_sub_cancel_right _ _

theorem transform_factor (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C)
    (hut : IsUnit T) (h₁ : U - B * C = A) (h₂ : B - U * Cᴴ = A * X) :
    A * (X + Cᴴ) * (T.map star)⁻¹ = B * Tᵀ := by
  have htu : IsUnit (T.map star) := by
    rw [← conjTranspose_transpose, isUnit_transpose, isUnit_conjTranspose]
    exact hut
  apply htu.mul_right_cancel
  rw [Matrix.mul_assoc,inv_left htu,mul_one,Matrix.mul_assoc,
    ← conjTranspose_transpose,conjugate_factor cs ht]
  rw [mul_add,← h₂,← h₁]
  noncomm_ring

theorem setup (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C) (hut : IsUnit T)
    (hj : IsUnit (denom X C)) :
    let A := T * (denom X C)⁻¹
    let U := Tᴴ⁻¹
    ∃ B, U - B * C = A ∧ B - U * Cᴴ = A * X ∧ squeeze T X C = B * Tᵀ := by
  intro A U
  have hu : U * Tᴴ = 1 := inv_left ((Matrix.isUnit_conjTranspose _).mpr hut)
  have ha : A * (1 + X * C) = T := by
    change T * (denom X C)⁻¹ * denom X C = T
    rw [Matrix.mul_assoc,inv_left hj,mul_one]
  obtain ⟨h₁,h₂⟩ := pair_relations ht hu ha (B := A * X + U * Cᴴ) rfl
  exact ⟨_,h₁,h₂,transform_factor cs ht hut h₁ h₂⟩

end
end Erdos366.Change
