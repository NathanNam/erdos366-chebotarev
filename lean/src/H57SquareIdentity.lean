import H57SquareNorm
namespace Erdos366.Hermite
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Algebraic completion of the square with scaling r. The transpose
enters the bilinear term. The norm uses the adjoint. -/
theorem complete_square (W v δ : n → ℂ) (B : Matrix n n ℂ) (hs : B.IsSymm)
    (hn : ‖B‖ < 1) (hv : v + B *ᵥ star v = W) (r : ℝ) :
    let X := (r : ℂ) • star v + δ
    (-(∑ i, ‖X i‖ ^ 2) + (2 * (r : ℂ) * (X ⬝ᵥ W) - X ⬝ᵥ B *ᵥ X).re) =
      r^2 * Q B W - (∑ i, ‖δ i‖ ^ 2) - (δ ⬝ᵥ B *ᵥ δ).re := by
  have hsym : star v ⬝ᵥ B *ᵥ δ = δ ⬝ᵥ B *ᵥ star v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  have hcross : (star δ ⬝ᵥ star v).re = (δ ⬝ᵥ v).re := by
    rw [Matrix.star_dotProduct, star_star, dotProduct_comm v,
      Complex.star_def, Complex.conj_re]
  dsimp only
  rw [← hermitian_norm_sum,← hermitian_norm_sum,Q_eq hn hv,← hv,mul_assoc (2 : ℂ),two_mul]
  simp only [star_add, star_smul, star_star, Complex.star_def, Complex.conj_ofReal,
    mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hsym, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    hcross, dotProduct_comm v]
  ring
end
end Erdos366.Hermite

