import SK227Group
import SK227Noise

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

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
open Finset
set_option maxHeartbeats 6200000

variable [Nonempty D]

theorem floor227 : (N:ℝ)+1 ≤ mean227 P := by
  rw [mean227,le_div_iff₀ (weightPos227 P),weight227,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (energyFloor227 P i) (P.weight_pos i).le

theorem meanNonneg227 : 0 ≤ mean227 P :=
  le_trans (by positivity) (floor227 P)

theorem minimum227 (κ : ℝ) :
    let α := opt227 (mean227 P)
    κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) + κ * ∑ i, P.weight i * lossRate α =
      κ * weight227 P * ((1-Real.eulerMascheroniConstant + Real.log (1+mean227 P))/2) := by
  intro α
  exact (costEq227 P α κ).trans (congrArg (κ * weight227 P * ·) (exact227 (meanNonneg227 P)))

theorem lower227 (α : ℝ) {κ : ℝ} (hk : 0 ≤ κ) :
    κ * weight227 P * ((1-Real.eulerMascheroniConstant + Real.log ((N:ℝ)+2))/2) ≤
      κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) + κ * ∑ i, P.weight i * lossRate α := by
  rw [costEq227]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk (weightPos227 P).le)
  have hh := Real.log_le_log (show 0 < (N:ℝ)+2 by positivity)
    (show (N:ℝ)+2 ≤ 1+mean227 P by linarith only [floor227 P])
  linarith only [hh,best227 (meanNonneg227 P) α]

/-- Explicit cutoff for any target stated per unit of sensor weight.
It is uniform over all positive scales and all choices of α. -/
theorem exceeds227 (α C : ℝ) {κ : ℝ} (hk : 0 < κ)
    (hN : Real.exp (2*C-1+Real.eulerMascheroniConstant) < (N:ℝ)+2) :
    κ * weight227 P * C <
      κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) + κ * ∑ i, P.weight i * lossRate α := by
  have hlog := (Real.lt_log_iff_exp_lt (show 0 < (N:ℝ)+2 by positivity)).mpr hN
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith only [hlog])
    (mul_pos hk (weightPos227 P))) (lower227 P α hk.le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floor227
#print axioms Erdos366.Skeleton.Neutral.meanNonneg227
#print axioms Erdos366.Skeleton.Neutral.minimum227
#print axioms Erdos366.Skeleton.Neutral.lower227
#print axioms Erdos366.Skeleton.Neutral.exceeds227
