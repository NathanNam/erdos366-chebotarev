import SK175Cross
import SK147Portal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- The exponential factor is at least its tangent at zero. -/
theorem constantLower241 : 4 < jointConstant := by
  have h₁ : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂ : 16/5 < Real.sqrt ((11 + 3 * Real.sqrt 17) / 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [h₁])
  have h₃ : 5/4 < Real.exp ((Real.sqrt 17 - 3) / 4) := by
    linarith only [h₁, Real.add_one_le_exp ((Real.sqrt 17 - 3) / 4)]
  unfold jointConstant
  calc
    (4:ℝ) = 16/5 * (5/4) := by norm_num
    _ < _ := mul_lt_mul h₂ h₃.le (by norm_num) (by positivity)

/-- Elementary numerical margin at the endpoint of the interpolation. -/
theorem logFive241 : 3/2 < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp (3/2) ^ 2 < (5:ℝ)^2 := by
    rw [sq, ← Real.exp_add, show (3:ℝ)/2 + 3/2 = 1 + 1 + 1 by norm_num,
      Real.exp_add, Real.exp_add, ← sq, ← pow_succ]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 3 ≠ 0)).trans
      (by norm_num)
  nlinarith only [h, Real.exp_pos (3/2)]

/-- Concavity at weight 1/y makes the endpoint lower bound uniform
over the full range of normalized sizes. -/
theorem allowance241 (y : ℝ) (hy : 1 ≤ y) : 3 / 2 < y * Real.log (1 + jointConstant / y) := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have hc := constant175.1
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 0 < 1 + jointConstant by positivity)
    (show (0 : ℝ) < 1 by norm_num) (show 0 ≤ 1/y by positivity)
    (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hy)) : 0 ≤ 1 - 1/y) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.log_one,
    mul_zero, add_zero, show 1/y * (1+jointConstant) + (1-1/y) * 1 =
      1+jointConstant/y by ring, one_div, ← div_eq_inv_mul] at h
  exact (logFive241.trans (Real.log_lt_log (by norm_num)
    (show 5 < 1 + jointConstant by linarith only [constantLower241]))).trans_le
      ((div_le_iff₀' hp).mp h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.constantLower241
#print axioms Erdos366.Skeleton.Neutral.logFive241
#print axioms Erdos366.Skeleton.Neutral.allowance241
