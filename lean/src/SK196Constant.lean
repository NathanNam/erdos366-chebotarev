import SK196Fibre
import SK196Descent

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


open scoped BigOperators

/-- The constant-tensor product formula for the cold price and the
specific means used by pairStates181. Complete each fibre before
applying the prime budget, with no replacement of thermal samples. -/
theorem constant196 (D : PairData181) {K : Type} [Field K] [NumberField K]
    (i : K →+* Qbar) {X : Type} [Fintype X] (L : Layout Plane X) {T : X → Qbar}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    {M : (K →+* ℂ) → ℝ} (ha : Gauss.Arch i T M)
    (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val))
    {t : ℝ} (ht : 0 < t) :
    (∑ u ∈ U, ∑ z ∈ V u, z.val.place.weight *
      (D.warm i u z ht).mean (fun s =>
        D.r.lab.price.real L (D.r.arena.emb ∘ T) -
          ((D.warm i u z ht).box.lab s).price.real L (D.r.arena.emb ∘ T))) ≤
      t * 𝔼 σ, M σ := by
  let R : Laws.Test Qbar := ⟨X, inferInstance, L, T, hn, hi⟩
  obtain ⟨_,hs,h⟩ := D.budget R t ht
  have hsum := hs.sum_le_tsum U (fun u _ => expected_nn D.image D.dom R ht u)
  refine le_trans ?_ ((fullFibre196 D i L hn hi U ht).trans_le
    (hsum.trans (h.trans (mul_le_mul_of_nonneg_left (descent196 i L hn hi ha) ht.le))))
  refine Finset.sum_le_sum fun u _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
    mul_nonneg z.val.place.weight_pos.le (lossNonneg196 D i L hi u z ht)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.constant196
