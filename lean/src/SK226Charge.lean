import SK226Cold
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

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

/-- No movement of signal radii. Monotone power penalties make the
new cold cost no larger than the unpenalized cost used by sensor210. -/
theorem charge226 {T b α ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    {F : Type} [Field F] [NumberField F] (i : K →+* F) (j : F →+* E₀)
    (Y : Gauss.Trial F ν[b] (P.Assign b))
    (hY : extend197 j Y = (P.rig ι₀ 1 T true b).trial) :
    let U := system196 d i ((embedding196 K).comp j)
    (Body.view U.cold.lab Y.tap + padBody226 Y U.arena U.cold
      (sensorW210 P T b α ε)).cost Y.env ≤
      (P.rig ι₀ 1 T true b).cold U₀ (wt (P.score 1 T 0 0) b) := by
  intro U
  refine (padLe226 _ _ _ _ (good196 _ d.r.good)).trans ?_
  change Y.price (restrict196 d.r.arena ((embedding196 K).comp j))
    d.r.lab (sensorW210 P T b α ε) ≤ _
  rw [← price197 d j (embedding196 K) Y d.r.lab, hY]
  exact (P.rig ι₀ 1 T true b).price_le (U₀).generic_cold (wt (P.score 1 T 0 0) b)
    (charges_zero P.weight α b ε) (charges_mono P.weight α hb hε)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge226
