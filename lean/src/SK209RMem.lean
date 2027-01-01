import SK209RPrice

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


/-- Ring membership form for products of the actual integral tap factors. -/
theorem spinMem209 {ν F : Type} [Field F] {χ : ν → F} (h : phases209 χ)
    {P : MvPolynomial ν F} (hi : P ∈ intPoly ν F) : spin209 χ P ∈ intPoly ν F := by
  rw [spin209, Gauss.expand le_rfl]
  refine (intPoly ν F).sum_mem fun d _ =>
    (intPoly ν F).mul_mem ?_ (intPoly_C (intPoly_coeff hi _))
  refine (intPoly ν F).prod_mem fun j _ => (intPoly ν F).pow_mem ?_ _
  exact (intPoly ν F).mul_mem (intPoly_C (phaseIntegral209 h j)) (intPoly_X j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spinMem209
