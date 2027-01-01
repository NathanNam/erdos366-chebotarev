import SK210Descent
import SK210Penalty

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

/-- Extract the assignment cardinal from the combined cost before
allowing the coefficient field to vary. -/
theorem arch210 {F : Type} [Field F] [NumberField F] (H B : InfinitePlace F → ℝ)
    (t u c : ℝ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight * (t * (u+H v) + (B v - c))) =
      (∑ v : InfinitePlace F, (Place.inf v).weight * (t * H v + (B v - c))) + t*u := by
  calc
    _ = ∑ v : InfinitePlace F,
        ((Place.inf v).weight * (t * H v + (B v - c)) + (Place.inf v).weight * (t*u)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,Place.sum_weight_inf,one_mul]

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

/-- A sensor trial can be represented over one number field at this
scale, including any finite collection of extra phases. -/
theorem sensorField210 (T b : ℝ) (U : Finset E₀) :
    ∃ F : IntermediateField K E₀, FiniteDimensional K F ∧ (∀ z ∈ U, z ∈ F) ∧
      ∃ B : Gauss.Trial F (Var (P.Assign b) P.Term) (P.Assign b),
        extend197 F.val.toRingHom B = (P.rig ι₀ 1 T true b).trial :=
  descent210 _ U

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arch210
#print axioms Erdos366.Skeleton.Neutral.sensorField210
