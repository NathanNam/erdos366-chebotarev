import SK158Beta
import SK158Error
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- The one-stage Price deduction uses the already quantified calibration
tests. This does not assert the existence of a calibration. -/
theorem priceAt (hp : padded d b) (ho : ordered d b) (hs : support d b) :
    Price d b := priceOfBeta d b ho hs (blockBeta d b hp ho)

theorem priceStages : EachStage (@Price) := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st h k
  exact priceAt D (st k) (h.pad k) (h.order k) (h.outside k)

/-- Input 10 discharged, preserving all the other hypotheses of upward12. -/
theorem upward11
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (ho : EachStage (@Old)) (hf : EachStage (@Fee))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward12 hc hn hr ha hx hb ho priceStages hf hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priceAt
#print axioms Erdos366.Skeleton.Neutral.priceStages
#print axioms Erdos366.Skeleton.Neutral.upward11
