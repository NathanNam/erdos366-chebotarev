import SK210Trial

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

/-- Common penalty parameter for normalized mean signal energy `u`. -/
def opt227 (u : ℝ) : ℝ := Real.log (1+u) / 2

/-- Archimedean energy and the power penalty per unit of weight. -/
def cost227 (u α : ℝ) : ℝ := Real.exp (-2*α) * u / 2 + PowerPrice.lossRate α

/-- The logarithmic tangent gives a lower bound at every common parameter. -/
theorem best227 {u : ℝ} (hu : 0 ≤ u) (α : ℝ) :
    (1 - Real.eulerMascheroniConstant + Real.log (1+u))/2 ≤ cost227 u α := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < Real.exp (-2*α) * (1+u) by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
  unfold cost227 PowerPrice.lossRate
  linarith only [h]

/-- At this parameter the argument of the logarithmic tangent is exactly one. -/
theorem exact227 {u : ℝ} (hu : 0 ≤ u) :
    cost227 u (opt227 u) = (1 - Real.eulerMascheroniConstant + Real.log (1+u))/2 := by
  have hp : 0 < 1+u := by positivity
  unfold cost227 PowerPrice.lossRate opt227
  rw [show -2 * (Real.log (1+u)/2) = -Real.log (1+u) by ring,
    Real.exp_neg, Real.exp_log hp]
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.opt227
#print axioms Erdos366.Skeleton.Neutral.cost227
#print axioms Erdos366.Skeleton.Neutral.best227
#print axioms Erdos366.Skeleton.Neutral.exact227
