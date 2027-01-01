import SK226Pad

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

variable {F B ν X : Type} [Field F] [Field B]
    (Y : Gauss.Trial F ν X)

theorem padGears226 : deform197 Y (padW226 Y) = (padTrial226 Y).gears := by
  have h : padW226 Y = (padTrial226 Y).gears.coeff := by
    funext x k
    change MvPolynomial.rename some (∏ s, Y.coeff s (k s) x) =
      ∏ s, MvPolynomial.rename some (Y.coeff s (k s) x)
    rw [map_prod]
  exact congrArg (deform197 Y) h

variable [Finite ν] (a : Arena F B) (p : PriceAt B) (w : ν → ℝ)

/-- The sum of the output legs, without the tap, at the padded weight. -/
def padBody226 : Body p.lab X :=
  ∑ s, ((padTrial226 Y).leg a p (pad w) s).atSite ((padTrial226 Y).site s)

theorem padMember226 :
    (deform197 Y (padW226 Y)).mapCoeff (a.eval (pad w)) ∈ (padBody226 Y a p w).lower := by
  rw [padGears226]
  exact ((padTrial226 Y).gears_gen a p (pad w)).mem

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padGears226
#print axioms Erdos366.Skeleton.Neutral.padBody226
#print axioms Erdos366.Skeleton.Neutral.padMember226
