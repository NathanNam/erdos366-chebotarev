import SK227Optimize
import SK226Raw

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

def weight227 := ∑ i, P.weight i
def mean227 :=
  (∑ i, P.weight i * (𝔼 τ : K →+* ℂ, power226 P τ i)) / weight227 P

omit [Fintype X] [Fintype J] [NumberField K] in
theorem weightPos227 [Nonempty D] : 0 < weight227 P :=
  sum_pos (fun i _ => P.weight_pos i) univ_nonempty

/-- Exact cost of the chosen estimate after the cardinal term
has disappeared, keeping the original lossRate. -/
theorem costEq227 [Nonempty D] (α κ : ℝ) :
    κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) + κ * ∑ i, P.weight i * lossRate α =
      κ * weight227 P * cost227 (mean227 P) α := by
  have he : (𝔼 τ : K →+* ℂ, rate226 P α τ) = Real.exp (-2*α) *
      ∑ i, P.weight i * (𝔼 τ : K →+* ℂ, power226 P τ i) := by
    unfold rate226
    rw [expect_sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_expect]
    ring
  rw [he, ← sum_mul]
  change κ / 2 * _ + κ * (weight227 P * lossRate α) = _
  unfold cost227 mean227
  have hn := (weightPos227 P).ne'
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weight227
#print axioms Erdos366.Skeleton.Neutral.mean227
#print axioms Erdos366.Skeleton.Neutral.weightPos227
#print axioms Erdos366.Skeleton.Neutral.costEq227
