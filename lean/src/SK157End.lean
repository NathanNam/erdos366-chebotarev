import SK157Flag
import SK157Read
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
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- The tests need not be equal as lists. In every laboratory they give
the same reading, even with a common base of arbitrary complexity. -/
theorem zeroRead (hw : (b.family p v).w = 0) (a : Plan d G) (l : ℕ)
    (Z : ScaledModel v.val a.κ₀) :
    (changed d b t U a l p v).read Z = (plain d b t U a l).read Z := by
  rw [changed,plain,zeroTest,WindowPrice.Test.read_add,WindowPrice.Test.read_add]
  refine congrArg (fun r => (base (first d a) b.pr l).read Z ⊔ r) (le_antisymm ?_ ?_)
  · exact extension_read_le _ Z _ _ _ _ (flagFromPlain d b t U p v hw)
  · exact extension_read_le _ Z _ _ _ _ (plainFromFlag d b t U p v hw)

/-- Exact at any G, prefix, prime and place of zero weight. -/
theorem zeroAt (hw : (b.family p v).w = 0) (a : Plan d G) (l : ℕ)
    (sys : WindowPrice.System E) :
    Calibration.net (first d a) (sys.W v.val a.κ₀) (changed d b t U a l p v) =
    Calibration.net (first d a) (sys.W v.val a.κ₀) (plain d b t U a l) := by
  unfold Calibration.net
  rw [(sys.W_transfer v.val a.pos).cost_congr (zeroRead d b t U p v hw a l)]

/-- No lower bound on depth gaps or scale is needed for this equality. -/
theorem zeroStage : ZeroChange d b := by
  refine ⟨0,fun t _ => ⟨0,fun U _ _ sys q _ => ?_⟩⟩
  exact Filter.Eventually.of_forall fun G l _ _ p _ v hw =>
    zeroAt d b t U p v hw (q G) l sys

theorem zeroStages : EachStage (@ZeroChange) := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st _ k
  exact zeroStage D (st k)

/-- Input 8 removed from the existing implication, with the same conclusion. -/
theorem upward12
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (ho : EachStage (@Old))
    (hp : EachStage (@Price)) (hf : EachStage (@Fee))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward13 hc hn hr ha hx hb zeroStages ho hp hf hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zeroRead
#print axioms Erdos366.Skeleton.Neutral.zeroAt
#print axioms Erdos366.Skeleton.Neutral.zeroStage
#print axioms Erdos366.Skeleton.Neutral.zeroStages
#print axioms Erdos366.Skeleton.Neutral.upward12
