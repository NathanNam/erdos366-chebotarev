import SK154Realize
import SK154Limit
import SK154Residual
import SK154Round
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

/-- Hypothesis 12, with exactly the quantifiers of SK149Stages.
The residual and the simultaneous rounding are chosen after the weights.
The order and support are supplied for every k, including zero. -/
theorem stageExistence : StageExistence := by
  intro K _ _ _ hi a c hxy W hw _ m _ he I J M _ _ _ d hD Y hy t ht
  obtain ⟨A,hA,hsq⟩ := weightedResidual d t ht hi
  obtain ⟨G,hs,ha⟩ := weightedRounding d t ht A hA
  refine realizePadding d W Y t hD hw hy hxy he G
    (fun i τ => weightedScale d t ht G i τ (hs i τ)) ?_
  intro τ w
  rw [← hsq τ w]
  exact weightedForms d t A G hs ha τ w

/-- The original conditional endpoint with just the stage input removed. -/
theorem upward16
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hd : EachStage (@determinantSum))
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (hz : EachStage (@ZeroChange)) (ho : EachStage (@Old))
    (hp : EachStage (@Price)) (hf : EachStage (@Fee))
    (hg : Quotients) (hsf : Centered)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward hc hn hr hd ha hx hb hz ho hp hf stageExistence hg hsf hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stageExistence
#print axioms Erdos366.Skeleton.Neutral.upward16
