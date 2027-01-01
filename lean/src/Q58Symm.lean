import Q58Relations
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

theorem inverse_slide (xs : X.IsSymm) (cs : C.IsSymm) (hj : IsUnit (denom X C)) :
    ((denom X C)⁻¹ * X).IsSymm := by
  have eq : denom X C * X = X * (denom X C)ᵀ := by
    unfold denom
    rw [transpose_add, transpose_mul, xs.eq, cs.eq, transpose_one]
    noncomm_ring
  apply hj.mul_left_cancel
  rw [transpose_mul,xs.eq,transpose_nonsing_inv,← Matrix.mul_assoc,eq,Matrix.mul_assoc,
    inv_right ((isUnit_transpose _).mpr hj),mul_one,← Matrix.mul_assoc,inv_right hj,one_mul]

omit [DecidableEq n] in
theorem symmetric_product (h : X.IsSymm) : (T * X * Tᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose, transpose_mul, h.eq,Matrix.mul_assoc]

theorem first_symmetric (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C)
    (hut : IsUnit T) : (Tᴴ⁻¹ * Cᴴ * Tᵀ).IsSymm := by
  have ht' := (isUnit_conjTranspose T).mpr hut
  have hs : (Tᴴ * (Tᴴ⁻¹ * Cᴴ * Tᵀ) * Tᴴᵀ).IsSymm := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_right ht', one_mul,Matrix.mul_assoc,
      conjugate_factor cs ht]
    rw [IsSymm,transpose_mul, transpose_sub, transpose_one,transpose_mul, cs.eq,cs.conjTranspose.eq]
    noncomm_ring
  rw [IsSymm,transpose_mul,transpose_transpose,transpose_mul,← Matrix.mul_assoc] at hs
  exact ht'.mul_left_cancel (((isUnit_transpose _).mpr ht').mul_right_cancel hs)

theorem symmetric_squeeze (xs : X.IsSymm) (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C)
    (hut : IsUnit T) (hj : IsUnit (denom X C)) : (squeeze T X C).IsSymm := by
  obtain ⟨B,_,h₂,h₃⟩ := setup cs ht hut hj
  rw [h₃,sub_eq_iff_eq_add.mp h₂,add_mul,Matrix.mul_assoc T _ X]
  exact (symmetric_product (inverse_slide xs cs hj)).add (first_symmetric cs ht hut)

end
end Erdos366.Change
