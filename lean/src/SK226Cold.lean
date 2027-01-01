import SK226Member
import SK226ColdTape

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

attribute [local instance] Cone.costs

variable {F B ν X : Type} [Field F] [Field B] [Finite X] [Nonempty X] [Finite ν]
  (Y : Gauss.Trial F ν X) (a : Arena F B) (p : PriceAt B) (w : ν → ℝ)

/-- Adding the ignored variable at weight zero costs no more than the original
trial. At each stage the new tape is an evaluation of the original tape at
variables of the prescribed valuations, so coefficient dominance applies. -/
theorem padLe226 (hg : Gauss.Good a p) :
    (Body.view p.lab Y.tap + padBody226 Y a p w).cost Y.env ≤ Y.price a p w := by
  change (padTrial226 Y).price a p (pad w) ≤ _
  obtain ⟨R,hR⟩ := Y.env.rows_exists
  refine le_of_tendsto_of_tendsto' ((padTrial226 Y).tendsto_stage a hR.symm p (pad w))
    (Y.tendsto_stage a hR.symm p w) fun r => ?_
  rw [Gauss.Trial.stage, Gauss.Trial.stage, Gauss.Trial.tape_ord, Gauss.Trial.tape_ord]
  let z := fun i : ν => a.x (pad w) (some i)
  have he : a.eval (pad w) ∘ ((padTrial226 Y).tape R r).total =
      MvPolynomial.eval₂Hom a.emb z ∘ (Y.tape R r).total := by
    rw [padTape226]
    exact funext fun _ => padEval226 a w _
  have hn := Gauss.eval_ne (hg.inj (pad w)) ((padTrial226 Y).tape_ne R r)
  rw [he] at hn
  have hz (i : ν) : p.av (z i) = Real.exp (-w i) := hg.generic.av_x (pad w) (some i)
  have hd : Gauss.Dominates a p a p := by
    intro _ _ L T _
    exact le_rfl
  refine sub_le_sub_right ?_ _
  exact (congrArg (p.price.real (Y.tape R r).lay) he).le.trans
    (hd.eval hg _ (Y.tape_int R r) z w hz hn)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padLe226
