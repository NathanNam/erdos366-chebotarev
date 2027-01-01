import SK155Identify
import SK155Uniform
import SK155Sum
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

variable (W : Family E) (Y : System E (Module.finrank ℚ E) n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (s : ℕ → Stage d)

theorem realizedLogs (h : Realizes d W Y t s) : LogLimits d s :=
  stageLogs d s (rawQ_smul d) (rawUniform d W Y t s h)

theorem realizedBlocks (h : Realizes d W Y t s) : BlockLimit d s := by
  have hl := realizedLogs d W Y t s h
  intro j
  cases j with
  | none =>
    simp only [fun k => graphSym d (s k) (h.order k),ShortRows.size,
      Nat.cast_add,Nat.cast_one,baseG]
    exact stageSymLimit d s hl
  | some j =>
    simp only [fun k => graphScalar d (s k) (h.order k),ShortRows.size,
      Nat.cast_one,one_mul,baseG]
    exact stageScalarLimit d s hl j

theorem realizedFlags (h : Realizes d W Y t s) : FlagLimit d W s := by
  intro p v
  have hl := realizedLogs d W Y t s h
  simp only [fun k => graphCentered d (s k) (h.order k), h.family]
  exact stageCenteredLimit d s hl (W p v).f ((W p v).w * Real.log p.val)

/-- The full original input 13, including the universal quantifier over s. -/
theorem quotients : Quotients := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st h
  exact realizedBlocks D T Z u st h

/-- The full original input 14, at each place and for the same universal s. -/
theorem centered : Centered := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st h
  exact realizedFlags D T Z u st h

/-- Inputs 12 through 14 are now supplied by proof. -/
theorem upward14
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hd : EachStage (@determinantSum))
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (hz : EachStage (@ZeroChange)) (ho : EachStage (@Old))
    (hp : EachStage (@Price)) (hf : EachStage (@Fee))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward16 hc hn hr hd ha hx hb hz ho hp hf quotients centered hpacket htransport scan

/-- The stage comparison is now sufficient for weighted Corollary 8.5. -/
theorem weightedOfGraph (hrr : EachStage (@graphRR)) : Erdos366.Register.s8_5 :=
  realizeFrame hrr stageExistence quotients centered

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quotients
#print axioms Erdos366.Skeleton.Neutral.centered
#print axioms Erdos366.Skeleton.Neutral.upward14
