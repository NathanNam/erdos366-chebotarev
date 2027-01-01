import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
set_option autoImplicit false

variable {n : Type} [Fintype n] [DecidableEq n] {X C T A Y : Matrix n n ℂ}

theorem j_unit (hx : ‖X‖ < 1) (hc : ‖C‖ < 1) : IsUnit (1 + X * C) := by
  rw [← sub_neg_eq_add]
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_neg]
  calc
    ‖X * C‖ ≤ ‖X‖ * ‖C‖ := norm_mul_le X C
    _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left hc.le (norm_nonneg _)
    _ < 1 := by rwa [mul_one]

theorem t_unit (hc : ‖C‖ < 1) (ht : Tᴴ * T = 1 - Cᴴ * C) : IsUnit T := by
  apply isUnit_of_mul_isUnit_right (x := Tᴴ)
  rw [ht]
  apply isUnit_one_sub_of_norm_lt_one
  rw [l2_opNorm_conjTranspose_mul_self, ← sq, sq_lt_one_iff₀ (norm_nonneg _)]
  exact hc

/-- A positive product has its norm in its spectrum in positive dimension.
The strict norm bound follows by excluding the endpoint 1 using invertibility. -/
theorem strict_defect : IsStrictlyPositive (1 - X * Xᴴ) ↔ ‖X‖ < 1 := by
  have hp : 0 ≤ X * star X := mul_star_self_nonneg X
  have he : ‖X * star X‖ < 1 ↔ ‖X‖ < 1 := by
    rw [CStarRing.norm_self_mul_star, ← sq, sq_lt_one_iff₀ (norm_nonneg _)]
  rw [← he, ← star_eq_conjTranspose]
  constructor
  · intro h
    obtain hs | ht := subsingleton_or_nontrivial (Matrix n n ℂ)
    · rw [Subsingleton.elim (X * star X) 0, norm_zero]
      exact zero_lt_one
    have hu := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr (sub_nonneg.mp h.nonneg)
    refine lt_of_le_of_ne hu (fun hn => ?_)
    have hm := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hp
    rw [hn, spectrum.mem_iff, map_one] at hm
    exact hm h.isUnit
  · intro h
    apply (isUnit_one_sub_of_norm_lt_one h).isStrictlyPositive
    exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp h.le)

theorem strict_image (hx : ‖X‖ < 1) (ha : IsUnit A)
    (he : 1 - Y * Yᴴ = A * (1 - X * Xᴴ) * Aᴴ) : ‖Y‖ < 1 := by
  rw [← strict_defect, he, ← star_eq_conjTranspose A]
  exact ha.isStrictlyPositive_star_right_conjugate_iff.mpr (strict_defect.mpr hx)

end Erdos366.Change
