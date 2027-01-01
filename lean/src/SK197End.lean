import SK197Extend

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

attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {K ν X : Type} [Field K] [NumberField K] [Finite ν] [Fintype X] [Nonempty X]
    (D : PairData181) (T : Gauss.Trial K ν X)
    (W : InfinitePlace K → X → T.gears.idx → MvPolynomial (Option ν) K)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace K → ν → ℝ) (M H : InfinitePlace K → ℝ)
    (C : ℝ)
variable (B : InfinitePlace K → Body (system196 D (RingHom.id K) ((embedding196 K).comp (algebraMap K (AlgebraicClosure K)))).cold.lab X)
    (he : ∀ v x, atOne (W v x) = T.gears.coeff x)
    (hc : ∀ v, (deform197 T (W v)).mapCoeff ((system196 D (RingHom.id K) ((embedding196 K).comp (algebraMap K (AlgebraicClosure K)))).arena.eval (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v))) ∈ (B v).lower)
    (ha : ∀ (v : InfinitePlace K) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      ∃ g : X → ℝ, (∀ x, 0 ≤ g x + C) ∧ (𝔼 x, g x) ≤ H v ∧
        ∀ x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom v.embedding z (W v x k)‖^2) ≤ Real.exp (2*g x))
    (V : Finset (FinPlace K))

set_option maxHeartbeats 9200000
set_option maxRecDepth 10000
include hk hb hε he hc ha


/-- Two-state estimate on trial prices. The deformation has no unit
requirement. The one-copy assignment majorants may have either sign.
Both concentration errors have been removed. -/
theorem concrete197 :
    let U := system196 D (algebraMap K (AlgebraicClosure K)) (embedding196 K)
    let J := (extend197 (algebraMap K (AlgebraicClosure K)) T).price U.arena
    let c := J U.cold w
    (∑ v ∈ V, v.place.weight * (c - U.mean v (κ/b)
      (fun y => J (U.lab y) w))) ≤
    ∑ v : InfinitePlace K, (Place.inf v).weight *
      ((κ/b) * (Real.log (Nat.card X)/2 + H v) +
      ((Body.view (system196 D (RingHom.id K) ((embedding196 K).comp (algebraMap K (AlgebraicClosure K)))).cold.lab T.tap + B v).cost T.env - c) +
      (κ/ε) * (J U.cold (w + (-ε) • f) - c)) := by
  let i := algebraMap K (AlgebraicClosure K)
  let e := embedding196 K
  have heq : (extend197 i T).price (system196 D i e).arena =
      T.price (system196 D (RingHom.id K) (e.comp i)).arena :=
    funext fun p => funext fun a => price197 D i e T p a
  dsimp only
  rw [heq]
  exact rear197 D (e.comp i) T W hk hb hε w f s M H C B he hc ha V

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.concrete197
