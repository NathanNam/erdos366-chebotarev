import SK181PairStates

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


variable {K X : Type} [Field K] [NumberField K] [Fintype X] {t : ℝ}

/-- The integral tensor pays a nonnegative loss at every selected
conditional box, including boxes outside the finite set being charged. -/
theorem lossNonneg196 (D : PairData181) (i : K →+* Qbar)
    (L : Layout Plane X) {T : X → Qbar} (hi : ∀ x, IsIntegral ℤ (T x))
    (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) (ht : 0 < t) :
    0 ≤ (D.warm i u z ht).mean (fun s =>
      D.r.lab.price.real L (D.r.arena.emb ∘ T) -
        ((D.warm i u z ht).box.lab s).price.real L (D.r.arena.emb ∘ T)) := by
  rw [D.r.const L T]
  let b := D.warm i u z ht
  exact b.mean.nonneg (Mean.bdd_of_continuous
    (continuous_const.sub (b.box.continuous_price L (D.r.arena.emb ∘ T))))
    (fun s => sub_nonneg.mpr (b.box.upper s L hi))

/-- For a constant tensor, summing every conditional box above the
selected rational places recovers the exact expected loss. -/
theorem fullFibre196 (D : PairData181) (i : K →+* Qbar)
    (L : Layout Plane X) {T : X → Qbar} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (U : Finset (FinPlace ℚ)) (ht : 0 < t) :
    (∑ u ∈ U, ∑ z : PPlace K u.resPrime.val, z.val.place.weight *
      (D.warm i u z ht).mean (fun s =>
        D.r.lab.price.real L (D.r.arena.emb ∘ T) -
          ((D.warm i u z ht).box.lab s).price.real L (D.r.arena.emb ∘ T))) =
    ∑ u ∈ U, expected (fromLibrary D.cold.toPrice) (liftLaws D.law)
      (⟨X, inferInstance, L, T, hn, hi⟩ : Laws.Test Qbar) ht u := by
  let G := fromLibrary D.cold.toPrice
  let R : Laws.Test Qbar := ⟨X, inferInstance, L, T, hn, hi⟩
  let f : Rear.Losses t := fun _ q => Laws.gap G R q
  have hm := Rear.all_places D.marg i f (D.budget R t ht).1 U
  refine Eq.trans ?_ hm.symm
  unfold Empirical.wanted
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  let b := D.warm i u z ht
  refine congrArg (fun a => z.val.place.weight * a) ?_
  exact b.agrees _ (f u)
    (continuous_const.sub (b.box.continuous_price L (D.r.arena.emb ∘ T)))
    (gap_cont G R).measurable (fun s q _ h =>
      congrArg₂ (· - ·) (D.r.const L T) (h L T))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lossNonneg196
#print axioms Erdos366.Skeleton.Neutral.fullFibre196
