import SK227Bound
import SK226Zoom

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

open PowerPrice Asymptotic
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

/-- The best uniform choice of α in the zero-shift estimate.
This is an upper bound on the weighted sum in the sensor comparison,
not a claim of optimality among all possible deformations. -/
theorem optimized227 [Nonempty D] (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) :
    ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K)) (κ : ℝ), 0 < κ →
    ∀ (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      κ * weight227 P * ((1-Real.eulerMascheroniConstant + Real.log (1+mean227 P))/2) := by
  filter_upwards [actual226 P d Z v₀] with T hT
  intro V κ hk g hb hg
  exact (hT V (opt227 (mean227 P)) κ hk g hb hg).trans_eq (minimum227 P κ)

omit [Nonempty X] in
theorem bestTotal227 [Nonempty D] (α : ℝ) {κ : ℝ} (hk : 0 ≤ κ) :
    κ * weight227 P * ((1-Real.eulerMascheroniConstant + Real.log (1+mean227 P))/2) ≤
      κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) + κ * ∑ i, P.weight i * lossRate α := by
  rw [costEq227]
  exact mul_le_mul_of_nonneg_left (best227 (meanNonneg227 P) α) (mul_nonneg hk (weightPos227 P).le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.optimized227
#print axioms Erdos366.Skeleton.Neutral.bestTotal227
