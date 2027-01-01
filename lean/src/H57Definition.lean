import H57Stable
import H57Mono
import H57Square
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator

variable (b : ℕ) (y : n → ℂ) (Z : Matrix n n ℂ)

/-- The polynomial inside the exponential in Spectral 4113. -/
def generator : MvPolynomial n ℂ :=
  linearG y - C ((2 * (b : ℂ))⁻¹) * ∑ i, X i * ∑ j, C (Z i j) * X j

/-- The exact coefficient of the formal exponential, through degree |k|. -/
def hermite (k : n →₀ ℕ) : ℂ :=
  ((∏ i, (k i).factorial : ℕ) : ℂ) * eCoeff (generator b y Z) k

omit [DecidableEq n] in
theorem generator_eval (z : n → ℂ) :
    eval z (generator b y Z) = z ⬝ᵥ y - (2 * (b : ℂ))⁻¹ * (z ⬝ᵥ Z *ᵥ z) := by
  simp only [generator,linearG,map_sub,map_mul,map_sum,eval_C,eval_X,dotProduct,mulVec]

omit [DecidableEq n] in
theorem generator_constant : constantCoeff (generator b y Z) = 0 := by
  simp [generator,linearG]

omit [DecidableEq n] in
theorem hermite_zero : hermite b y Z 0 = 1 := by
  simp [hermite,eCoeff_zero]

theorem hermite_monomial (k : n →₀ ℕ) : hermite b y 0 k = ∏ i, y i ^ k i := by
  have he : generator b y 0 = linearG y := by simp [generator]
  rw [hermite,he,eCoeff,eTrunc]
  exact monomial_value y k _ (Nat.lt_succ_self _)

end
end Erdos366.Hermite
