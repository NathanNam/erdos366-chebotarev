import Q58Boundary
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

theorem diagonal_bound (f : n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) : (diagonal f)ᴴ * diagonal f ≤ 1 := by
  rw [← star_eq_conjTranspose]
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
  rw [CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg _), l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf

theorem diagonal_unitary (f : n → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    (diagonal f)ᴴ * diagonal f = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  have h : (fun i => star f i * f i) = (fun _ => (1 : ℂ)) := by
    funext i
    rw [Pi.star_apply,Complex.star_def,Complex.conj_mul',hf,Complex.ofReal_one,one_pow]
  rw [h,diagonal_one]

variable (V : E →L[ℂ] (n → ℂ)) (ρ : n → ℝ)

def phases (z : E) : Matrix n n ℂ :=
  diagonal (fun i => (Real.exp (ρ i) : ℂ)⁻¹ * V z i)

omit [Fintype n] in
theorem phases_zero : phases V ρ 0 = 0 := by simp [phases]

omit [Fintype n] [DecidableEq n] in
theorem phase_size (z : E) (i : n) :
    ‖(Real.exp (ρ i) : ℂ)⁻¹ * V z i‖ = (Real.exp (ρ i))⁻¹ * ‖V z i‖ := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem phases_disk (hv : ∀ i, ‖V z i‖ ≤ Real.exp (ρ i)) : Admissible (phases V ρ) z := by
  constructor
  · let g := LinearMap.toContinuousLinearMap (diagonalLinearMap n ℂ ℂ)
    let f : n → ℂ := fun i => (Real.exp (ρ i) : ℂ)⁻¹
    exact (g.analyticAt _).comp ((analyticAt_const (v := f)).mul (V.analyticAt z))
  apply diagonal_bound
  intro i
  rw [phase_size]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by rw [mul_one]; exact hv i)

theorem phases_torus (hv : ∀ i, ‖V z i‖ = Real.exp (ρ i)) :
    (phases V ρ z)ᴴ * phases V ρ z = 1 := by
  apply diagonal_unitary
  intro i
  rw [phase_size,hv i,inv_mul_cancel₀ (Real.exp_pos _).ne']

end
end Erdos366.Change
