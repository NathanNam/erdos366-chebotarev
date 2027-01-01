import Q58Solution
import Q58Fixed
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

variable {v w W z : n → ℂ}

omit [DecidableEq n] in
theorem paired_vector (hw : Tᴴ *ᵥ w = v - Cᴴ *ᵥ star v) (z : n → ℂ) :
    star w ⬝ᵥ T *ᵥ z = star v ⬝ᵥ z - v ⬝ᵥ C *ᵥ z := by
  have h := congrArg star hw
  rw [star_mulVec,conjTranspose_conjTranspose,star_sub,star_mulVec,
    conjTranspose_conjTranspose,star_star] at h
  rw [dotProduct_mulVec,h,sub_dotProduct,dotProduct_mulVec v]

omit [DecidableEq n] in
theorem paired_shift (xs : X.IsSymm) (hv : v + X *ᵥ star v = W)
    (hz : z + X *ᵥ C *ᵥ z = W) :
    star v ⬝ᵥ z - v ⬝ᵥ C *ᵥ z = star v ⬝ᵥ W - W ⬝ᵥ C *ᵥ z := by
  have he : (X *ᵥ star v) ⬝ᵥ C *ᵥ z = star v ⬝ᵥ X *ᵥ C *ᵥ z := by
    rw [dotProduct_comm,← xs.eq,dotProduct_transpose_mulVec,xs.eq]
  have hg := congrArg (fun q => star v ⬝ᵥ q) hz
  have hh := congrArg (fun q => q ⬝ᵥ C *ᵥ z) hv
  rw [← hg,← hh,dotProduct_add,add_dotProduct,he]
  abel

/-- The identity holds in ℂ before taking the real part. -/
theorem complex_change (xs : X.IsSymm) (hut : IsUnit T) (hj : IsUnit (denom X C))
    (hv : v + X *ᵥ star v = W) :
    star (liftSolution T C v) ⬝ᵥ moved T X C W =
      star v ⬝ᵥ W - W ⬝ᵥ (C * (denom X C)⁻¹) *ᵥ W := by
  let z := (denom X C)⁻¹ *ᵥ W
  have hz : z + X *ᵥ C *ᵥ z = W := by
    have he : denom X C *ᵥ z = W := by
      unfold z
      rw [mulVec_mulVec,inv_right hj,one_mulVec]
    rwa [denom,add_mulVec,one_mulVec,← mulVec_mulVec] at he
  rw [moved,← mulVec_mulVec,← mulVec_mulVec,paired_vector (lift_eq hut C v)]
  exact paired_shift xs hv hz

theorem real_change (xs : X.IsSymm) (cs : C.IsSymm) (ht : Tᴴ * T = 1 - Cᴴ * C)
    (hut : IsUnit T) (hj : IsUnit (denom X C)) (hx : ‖X‖ < 1) (hy : ‖squeeze T X C‖ < 1)
    (W : n → ℂ) : Q (squeeze T X C) (moved T X C W) =
      Q X W - (W ⬝ᵥ (C * (denom X C)⁻¹) *ᵥ W).re := by
  obtain ⟨v,hv,_⟩ := solution hx W
  rw [Q_eq hx hv, Q_eq hy (solution_moved cs ht hut hj hv),complex_change xs hut hj hv,
    Complex.sub_re]

end
end Erdos366.Change
