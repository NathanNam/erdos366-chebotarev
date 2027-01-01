import SK155End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

/-- Finite part of the product formula on any set containing the nonunit
places of the determinant. The logarithm convention in hasSum_finite_log
already covers zero. The caller supplies a nonzero determinant. -/
theorem finiteProduct {E : Type} [Field E] [NumberField E]
    (s : Finset Nat.Primes) (z : E) (_hz : z ≠ 0)
    (hs : ∀ p : Nat.Primes, p ∉ s → ∀ v : PPlace E p.val, v.val.abv z = 1) :
    weighted E s (fun _ v => -Real.log (v.val.abv z)) = RowSystem.avgLog z := by
  have h := (Global366.hasSum_finite_log z).tsum_eq
  rw [tsum_eq_sum (s := s) (fun p hp => by simp [hs p hp])] at h
  simp only [weighted, mul_neg, sum_neg_distrib, h, neg_neg, RowSystem.avgLog]

end
end Erdos366.Skeleton.Neutral

#print axioms Erdos366.Skeleton.Neutral.finiteProduct
