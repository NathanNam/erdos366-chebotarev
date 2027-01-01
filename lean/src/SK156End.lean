import SK156Endpoint
import SK156Cells
import SK156Product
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

variable (b : Stage d)

/-- The finite sum at a mesh endpoint is already the desired logarithm.
The archimedean average does not depend on g acting on its argument. -/
theorem cellProduct (hD : d.Regular) (hp : padded d b) (hs : support d b)
    (g : Gal(E/ℚ)) (m : ℕ) (hm : m < d.mesh.N) :
    weighted E b.pr (fun _ v =>
      -Real.log (v.val.abv (g (transformedDet d b g (d.mesh.z m))))) =
      RowSystem.avgLog (transformedDet d b g (d.mesh.z m)) :=
  (finiteProduct b.pr _ (stage_det_ne d b hp g (d.mesh.z m))
    (endpointUnit d b hD hs g m hm)).trans (avgLogTwist g _)

/-- The complete determinant identity for a single stage. All exchanges
of summation below are finite. No order condition is used. -/
theorem determinantAt (hD : d.Regular) (hp : padded d b) (hs : support d b) :
    determinantSum d b := by
  unfold determinantSum
  rw [graphLogCells d b hD hp]
  rw [show graphNu d b = _ from funext (fun p => funext (graphNuCells d b hD p))]
  rw [weightDistribute]
  refine sum_congr rfl fun g _ => ?_
  rw [weightDistribute]
  refine sum_congr rfl fun m hm => ?_
  rw [weightFactor,cellProduct d b hD hp hs g m (mem_range.mp hm)]

/-- Input 4, with the original quantifier over every realization
and every stage, including stage zero. -/
theorem determinantStages : EachStage (@determinantSum) := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D hD Z _ u _ st h k
  exact determinantAt D (st k) hD (h.pad k) (h.outside k)

/-- The previous conclusion with just the determinant premise removed. -/
theorem upward13
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (hz : EachStage (@ZeroChange)) (ho : EachStage (@Old))
    (hp : EachStage (@Price)) (hf : EachStage (@Fee))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward14 hc hn hr determinantStages ha hx hb hz ho hp hf hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cellProduct
#print axioms Erdos366.Skeleton.Neutral.determinantAt
#print axioms Erdos366.Skeleton.Neutral.determinantStages
#print axioms Erdos366.Skeleton.Neutral.upward13
