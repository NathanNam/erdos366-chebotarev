import SK226End
import SK210End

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

open Asymptotic

theorem actual226 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) :
    ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K)) (α κ : ℝ), 0 < κ →
    ∀ (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) +
      κ * ∑ i, P.weight i * lossRate α := by
  filter_upwards [sensor210 P d Z v₀] with T hT
  intro V α κ hk g hb hg
  refine hT V α κ hk g hb hg (fun _ n => bill226 P n α κ) _ ?_
    (fun _ hε _ hn => identity226 P d T α (Nat.cast_pos.mpr hn) hε.le)
  intro ε hε
  have h (j) : bill226 P (Z.b j) α κ =
      (κ*(Fintype.card D:ℝ))/Z.b j * (Real.log (Nat.card (P.Assign (Z.b j)))/2) +
        κ/2 * (𝔼 τ : K →+* ℂ, rate226 P α τ) := by
    unfold bill226
    ring
  simp_rw [h]
  rw [mk_add, card210,zero_add,mk_const]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual226
