import H57Definition
import Mathlib.Tactic.FieldSimp
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator

variable (c : ℝ) (b : ℕ) (y : n → ℂ) (Z : Matrix n n ℂ)

def firstScale : n → ℂ := (Real.exp (-c) : ℂ) • y

def secondScale : Matrix n n ℂ := (Real.exp (-2*c) : ℂ) • Z

omit [DecidableEq n] in
theorem rescale_exp (hb : 2 ≤ b) (z : n → ℂ) :
    let X := ((Real.exp c / Real.sqrt b : ℝ) : ℂ) • z
    eval z (generator b y Z) =
      (Real.sqrt b : ℂ) * (X ⬝ᵥ firstScale c y) -
        (X ⬝ᵥ (secondScale c Z *ᵥ X)) / 2 := by
  intro X
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : (Real.exp c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hr : (Real.sqrt b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hb').ne'
  have hpow : (Real.sqrt b : ℂ)^2 = (b : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb'.le,Complex.ofReal_natCast]
  rw [generator_eval,firstScale,secondScale]
  have h2 : -2*c = -(c+c) := by ring
  simp only [X,smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,h2,Real.exp_neg, Real.exp_add,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_div]
  rw [← hpow]
  field_simp

omit [DecidableEq n] in
theorem scaled_sum (hb : 2 ≤ b) (k : n →₀ ℕ) (z : n → ℂ)
    (hz : ∀ i, ‖z i‖ = Real.sqrt (k i) / (Real.exp c / Real.sqrt b)) :
    ∑ i, ‖(((Real.exp c / Real.sqrt b : ℝ) : ℂ) • z) i‖^2 = ∑ i, (k i : ℝ) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hd : 0 < Real.exp c / Real.sqrt b := by positivity
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, norm_smul,Complex.norm_real,Real.norm_of_nonneg hd.le,hz,
      mul_div_cancel₀ _ hd.ne',Real.sq_sqrt (by positivity)]

end
end Erdos366.Hermite
