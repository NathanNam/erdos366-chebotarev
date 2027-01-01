import SK196ReadAny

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

variable {K : Type} [Field K] [NumberField K]
    {ν X : Type} [Finite ν] [Fintype X]

/- Specialization of pairAny196 at the ground field. -/
theorem raw197 (D : PairData181) (e : K →+* Qbar)
    (L : Layout Plane X)
    (S : X → MvPolynomial ν K) (hn : S ≠ 0)
    (hi : ∀ x d, IsIntegral ℤ ((S x).coeff d))
    (T : InfinitePlace K → X → MvPolynomial (Option ν) K)
    (he : ∀ v, atOne (T v) = S)
    {κ b ε : ℝ} (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε)
    (w f : ν → ℝ) (s : InfinitePlace K → ν → ℝ) (M H : InfinitePlace K → ℝ)
    (harch : ∀ (v : InfinitePlace K) (z : Option ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (T v x)‖ ^ 2) ≤ Real.exp (H v))
    (V : Finset (FinPlace K)) :
    let P := system196 D (RingHom.id K) e
    let C := P.cold.price.real L (P.arena.eval w ∘ S)
    (∑ v ∈ V, v.place.weight *
      (C - P.mean v (κ/b) (fun y =>
        (P.lab y).price.real L (P.arena.eval w ∘ S)))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        ((κ/b) * H v + (P.cold.price.real L
          (P.arena.eval (pad w + fun o => (κ/b) * o.elim (-M v) (s v)) ∘
            T v) - C) +
         (κ/ε) * (P.cold.price.real L
           (P.arena.eval (w + (-ε) • f) ∘ S) - C)) := by
  simpa only [Function.comp_def,MvPolynomial.map_id] using
    pairAny196 D (RingHom.id K) e L S hn hi T he hk hb hε w f s M H harch V

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw197
