import SK210Fit
import SK210Zoom
import SK196End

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

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

/-- The uncharged warm debit is bounded by the joint deformation
budget plus the exact loss rate. One need not optimize the finite
assignment cardinal, nor pay for the number of phase samples. -/
theorem sensor210 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) :
    ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K)) (α κ : ℝ), 0 < κ →
    ∀ (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    ∀ (L : ℝ → ℕ → ℝ) (C : ℝ),
    (∀ ε, 0 < ε → (mk Z.U fun j => L ε (Z.b j)) ≤ const Z.U C) →
    (∀ ε, 0 < ε → ∀ n : ℕ, 0 < n → deformation210 P d T n α ε κ (L ε n)) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
       C + κ * ∑ i, P.weight i * lossRate α := by
  have hs := (shared196 d K).1
  filter_upwards [zoom210 P Z v₀ hs] with T hz
  intro V α κ hk g hb hg L C hL h
  exact hz V α κ hk g hb hg L C hL (fun ε hε n hn =>
    fit210 P d hs V (Nat.cast_pos.mpr hn) hε hk (h ε hε n hn))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensor210
