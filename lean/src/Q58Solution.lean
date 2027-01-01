import Q58Relations
import Mathlib.Tactic.Abel
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

variable {v w W : n → ℂ}

/-- The transformed solution used in Spectral 4232–4239. -/
def liftSolution (T C : Matrix n n ℂ) (v : n → ℂ) : n → ℂ :=
  Tᴴ⁻¹ *ᵥ (v - Cᴴ *ᵥ star v)

theorem lift_eq (hut : IsUnit T) (C : Matrix n n ℂ) (v : n → ℂ) :
    Tᴴ *ᵥ liftSolution T C v = v - Cᴴ *ᵥ star v := by
  rw [liftSolution, mulVec_mulVec,inv_right ((isUnit_conjTranspose _).mpr hut),one_mulVec]

omit [DecidableEq n] in
theorem conjugate_eq (cs : C.IsSymm) (h : Tᴴ *ᵥ w = v - Cᴴ *ᵥ star v) :
    Tᵀ *ᵥ star w = star v - C *ᵥ v := by
  have e := congrArg star h
  rw [star_mulVec,conjTranspose_conjTranspose,star_sub,star_mulVec,
    conjTranspose_conjTranspose,star_star,← mulVec_transpose C,cs.eq] at e
  rwa [mulVec_transpose]

omit [DecidableEq n] in
theorem intertwine (h₁ : U - B * C = A) (h₂ : B - U * Cᴴ = A * X) (v : n → ℂ) :
    U *ᵥ (v - Cᴴ *ᵥ star v) + B *ᵥ (star v - C *ᵥ v) =
      A *ᵥ (v + X *ᵥ star v) := by
  rw [mulVec_add,mulVec_mulVec,← h₂,← h₁,sub_mulVec,sub_mulVec,mulVec_sub,mulVec_sub,
    mulVec_mulVec,mulVec_mulVec]
  abel

theorem solution_moved (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C) (hut : IsUnit T)
    (hj : IsUnit (denom X C)) (hv : v + X *ᵥ star v = W) :
    liftSolution T C v + squeeze T X C *ᵥ star (liftSolution T C v) = moved T X C W := by
  obtain ⟨B,h₁,h₂,h₃⟩ := setup cs ht hut hj
  rw [h₃,← mulVec_mulVec,conjugate_eq cs (lift_eq hut C v),moved,← hv]
  exact intertwine h₁ h₂ v

end
end Erdos366.Change
