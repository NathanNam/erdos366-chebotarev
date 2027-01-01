import Q58Norm
import Q58Fixed
import Q58Symm

namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false

variable {n : Type} [Fintype n] [DecidableEq n] {X L : Matrix n n ℂ}

/-- A contraction has both factors bounded by one, including the ordinary
transpose on the right of the rotation. -/
theorem rotate_factors (hl : Lᴴ * L ≤ 1) : ‖L‖ ≤ 1 ∧ ‖Lᵀ‖ ≤ 1 := by
  have ht := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl)).transpose.nonneg
  rw [transpose_sub, transpose_one, transpose_mul, conjTranspose_transpose,
    ← transpose_conjTranspose, ← star_eq_conjTranspose, sub_nonneg] at ht
  rw [← star_eq_conjTranspose] at hl
  have h₁ := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg L)).mpr hl
  have h₂ := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg Lᵀ)).mpr ht
  rw [CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg _)] at h₁
  rw [CStarRing.norm_self_mul_star, ← sq, sq_le_one_iff₀ (norm_nonneg _)] at h₂
  exact ⟨h₁,h₂⟩

/-- Spectral 4281–4285. Strictness survives a contractive rotation. -/
theorem rotate_strict (hx : ‖X‖ < 1) {L : Matrix n n ℂ} (hl : Lᴴ * L ≤ 1) : ‖L * X * Lᵀ‖ < 1 := by
  obtain ⟨h₁,h₂⟩ := rotate_factors hl
  calc
    ‖L * X * Lᵀ‖ ≤ ‖L * X‖ * ‖Lᵀ‖ := norm_mul_le _ _
    _ ≤ ‖L * X‖ * 1 := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
    _ = ‖L * X‖ := mul_one _
    _ ≤ ‖L‖ * ‖X‖ := norm_mul_le _ _
    _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ < 1 := by rwa [one_mul]

/-- A unitary rotation carries solutions to solutions. -/
theorem rotate_solution (hl : Lᴴ * L = 1) {v W : n → ℂ} (hv : v + X *ᵥ star v = W) :
    L *ᵥ v + (L * X * Lᵀ) *ᵥ star (L *ᵥ v) = L *ᵥ W := by
  rw [← mulVec_mulVec, mulVec_transpose, star_mulVec, vecMul_vecMul, hl, vecMul_one,
    ← mulVec_mulVec, ← mulVec_add, hv]

/-- Spectral 4173–4177. A unitary rotation preserves the quadratic form. -/
theorem rotate (xs : X.IsSymm) (hx : ‖X‖ < 1) {L : Matrix n n ℂ} (hl : Lᴴ * L = 1) (W : n → ℂ) :
    (L * X * Lᵀ).IsSymm ∧ ‖L * X * Lᵀ‖ < 1 ∧ Q (L * X * Lᵀ) (L *ᵥ W) = Q X W := by
  have hy := rotate_strict hx hl.le
  refine ⟨symmetric_product xs, hy, ?_⟩
  obtain ⟨v,hv,_⟩ := solution hx W
  rw [Q_eq hy (rotate_solution hl hv), Q_eq hx hv, dotProduct_mulVec, star_mulVec,
    vecMul_vecMul, hl, vecMul_one]

end Erdos366.Change
