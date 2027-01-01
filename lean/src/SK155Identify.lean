import SK155Order
import SK155Gamma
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
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.DMap
variable (b : Stage d)

/-- At one stage the symmetric graph term is exactly the sum of column
peaks in decreasing monomial order, averaged over the embeddings. -/
theorem graphSym (ho : ordered d b) :
    graphG d b none =
      ∑ i : Fin (n+1), stageGS d b none (symCoord i)
        (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0) := by
  unfold graphG
  rw [Fintype.sum_sum_type]
  simp [block]
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [gammaPure]
  simp only [stageGS,colPrevSym d b _ ho,colRowSym]

theorem graphScalar (ho : ordered d b) (s : S) :
    graphG d b (some s) = stageGS d b (some s) (scalarCoord s) (fun _ => True) := by
  unfold graphG
  rw [Fintype.sum_sum_type]
  simp [block]
  rw [gammaPure]
  simp only [stageGS,colPrevScalar d b _ ho,colRowScalar]

/-- The scalar rows have zero centered weight. The remaining terms use
the actual flag at the given place, with log p included exactly once. -/
theorem graphCentered (ho : ordered d b) (p : Nat.Primes) (v : PPlace E p.val) :
    graphFlag d b p v =
      ∑ i : Fin (n+1), ((b.family p v).w * Real.log p.val * ((i.val:ℝ) - n/2)) *
        stageGS d b none (flagRow (b.family p v).f i)
          (fun w => ∀ j : Fin (n+1), i < j →
            (∑ k, flagRow (b.family p v).f j k * w k) = 0) := by
  unfold graphFlag
  rw [Fintype.sum_sum_type]
  simp only [w, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [gammaLocal d b ho, mul_div_assoc]
  simp only [stageGS,colPrevFlag d b _ ho,colRowFlag]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.graphSym
#print axioms Erdos366.Skeleton.Neutral.graphScalar
#print axioms Erdos366.Skeleton.Neutral.graphCentered
