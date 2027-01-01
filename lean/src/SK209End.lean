import SK209Limit
import SK197End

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
variable {K F ν X Λ : Type} [Field K] [NumberField K] [Fintype Λ] [Nonempty Λ] [Field F] [NumberField F] [Finite ν] [Fintype X] [Nonempty X]
    (D : PairData181) (i : K →+* F) (jF : F →+* AlgebraicClosure K)
    (hj : jF.comp i = algebraMap K (AlgebraicClosure K))
    (χ : Λ → ν → F) (hχ : ∀ j, phases209 (χ j)) (T : Gauss.Trial F ν X)
    (W : InfinitePlace F → X → T.gears.idx → MvPolynomial (Option ν) F)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace F → ν → ℝ) (M H : InfinitePlace F → ℝ)
    (C : ℝ)
variable (B : InfinitePlace F → Body (system196 D i ((embedding196 K).comp jF)).cold.lab X)
    (he : ∀ v x, atOne (W v x) = T.gears.coeff x)
    (hc : ∀ v, (deform197 T (W v)).mapCoeff ((system196 D i ((embedding196 K).comp jF)).arena.eval (pad w + fun o : Option ν => (κ/b) * o.elim (-M v) (s v))) ∈ (B v).lower)
    (ha : ∀ (v : InfinitePlace F) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      ∃ g : Λ → X → ℝ, (∀ j x, 0 ≤ g j x + C) ∧ (𝔼 j, 𝔼 x, g j x) ≤ H v ∧
        ∀ j x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom v.embedding
          (fun o => v.embedding (lift209 (χ j) o) * z o) (W v x k)‖^2) ≤ Real.exp (2*g j x))
    (V : Finset (FinPlace K))
set_option maxHeartbeats 9200000
set_option maxRecDepth 10000
include hj hχ hk hb hε he hc ha

/-- A trial over a finite coefficient extension in the exact system of
shared196. The deformed body is tested only at the original phase. -/
theorem concrete209 :
    let U := system196 D (algebraMap K (AlgebraicClosure K)) (embedding196 K)
    let J := (extend197 jF T).price U.arena
    let c := J U.cold w
    (∑ v ∈ V, v.place.weight * (c - U.mean v (κ/b)
      (fun y => J (U.lab y) w))) ≤
    ∑ v : InfinitePlace F, (Place.inf v).weight *
      ((κ/b) * (Real.log (Nat.card X)/2 + H v) +
      ((Body.view (system196 D i ((embedding196 K).comp jF)).cold.lab T.tap + B v).cost T.env - c) +
      (κ/ε) * (J U.cold (w + (-ε) • f) - c)) := by
  let e := embedding196 K
  have heq : (extend197 jF T).price (system196 D (jF.comp i) e).arena =
      T.price (system196 D i (e.comp jF)).arena :=
    funext fun p => funext fun a => price197 D jF e T p a
  dsimp only
  rw [← hj, heq]
  exact rear209 D i (e.comp jF) χ hχ T W hk hb hε w f s M H C B he hc ha V

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.concrete209
