import Q58Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Exponential
namespace Erdos366.Hermite
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem hermitian_norm_sum (X : n → ℂ) :
    (star X ⬝ᵥ X).re = ∑ i, ‖X i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz for the bilinear quadratic term, using the same
operator norm as in the fixed point equation. -/
theorem bilinear_estimate (B : Matrix n n ℂ) (δ : n → ℂ) :
    ‖δ ⬝ᵥ B *ᵥ δ‖ ≤ ‖B‖ * ∑ i, ‖δ i‖ ^ 2 := by
  let e := EuclideanSpace.equiv n ℂ
  have h := norm_inner_le_norm (𝕜 := ℂ) (e.symm (star δ)) (e.symm (B *ᵥ δ))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change ‖(B *ᵥ δ) ⬝ᵥ star (star δ)‖ ≤ _ at h
  rw [star_star, dotProduct_comm] at h
  have he : ‖e.symm (star δ)‖ = ‖e.symm δ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖star δ i‖ ^ 2) = _
    simp only [Pi.star_apply, norm_star]
    rfl
  rw [he] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec (e.symm δ))
    (norm_nonneg _)).trans_eq ?_)
  rw [mul_left_comm, ← sq, EuclideanSpace.norm_sq_eq]
  rfl
end
end Erdos366.Hermite

