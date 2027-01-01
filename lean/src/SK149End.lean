import SK149Sequence
import SK149Flags
import SK149Blocks
import SK149LogLimit
import SK149Left
import GainSupport
import ColumnGlobal

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (T : Family E) (Y : System E (Module.finrank ℚ E) n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (st : ℕ → Stage d)

/-- Remove the scale only after taking each graph limit separately. -/
theorem removeScale (hn : 0 < n) (he : Even n) (hw : Wdata x y T)
    (ht : d.positiveBound t) (h : Realizes d T Y t st)
    (hrr : ∀ k, graphRR d (st k)) (hg : BlockLimit d st) (hf : FlagLimit d T st) :
    d.PositiveStatement Y T t := by
  have lim := (((sumBlocks d st hn he hg).add (sumFlags d T Y t st h hw hf)).add
    (logLimit d T Y t st h ht)).add_const (leafEnergy d + packetContacts d)
  have hle : (∑' p, d.lengthPrime Y p) ≤
      frameBlocks d + (Module.finrank ℚ E:ℝ) * (∑' p, metricFlags T n p) +
      (d.rows.logdet + d.positiveFee t - packetLoss d) + (leafEnergy d + packetContacts d) := by
    apply ge_of_tendsto' lim
    intro k
    have hk := hrr k
    unfold graphRR at hk
    rw [leftBridge d (st k) (h.outside k),h.system k] at hk
    linarith only [hk]
  change (∑' p, d.lengthPrime Y p) ≤ frameBlocks d +
    (Module.finrank ℚ E:ℝ) * (∑' p, metricFlags T n p) + d.packetCosts +
      (d.rows.logdet + d.positiveFee t)
  linarith only [hle,packetBridge d]

/-- No input to this deduction assumes the weighted conclusion. -/
theorem realizeFrame (hrr : EachStage (@graphRR)) (hs : StageExistence)
    (hg : Quotients) (hf : Centered) : Erdos366.Register.s8_5 := by
  intro K _ _ _ hi a c hnrat F hw hS m hm he I J M _ _ _ D hD Z hZ u hu
  obtain ⟨s,h⟩ := hs K hi a c hnrat F hw hS m hm he I J M D hD Z hZ u hu
  exact removeScale D F Z u s hm he hw hu h
    (hrr K hi a c hnrat F hw hS m hm he I J M D hD Z hZ u hu s h)
    (hg K hi a c hnrat F hw hS m hm he I J M D hD Z hZ u hu s h)
    (hf K hi a c hnrat F hw hS m hm he I J M D hD Z hZ u hu s h)

/-- The paper also asserts convergence. This holds even before using stability. -/
def SeriesConverges : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a c : K), Nonrational a c →
    ∀ F : Family K, Wdata a c F → Summable (fun p => sourceGain F p - sourceCost F p)

theorem seriesConverges : SeriesConverges := by
  intro K _ _ a c h F hw
  exact ((gain_summable h hw).hasSum.sub (cost_sum hw)).summable

/-- Part 2. The full stable comparison, with a separate search premise only
in the final deduction. All graph bounds refer to the same padded stages. -/
theorem upward
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hd : EachStage (@determinantSum))
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange)) (hb : EachStage (@Cold))
    (hz : EachStage (@ZeroChange)) (ho : EachStage (@Old))
    (hp : EachStage (@Price)) (hf : EachStage (@Fee))
    (hst : StageExistence) (hg : Quotients) (hsf : Centered)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  have graph := everyGraph hc hn hr hd ha hx hb hz ho hp hf
  have h8 := realizeFrame graph hst hg hsf
  have comparison : WeightedComparison := length_iff.mp (length_of_positive h8)
  have stable := global_comparison comparison hpacket htransport
  have hA : Erdos366Paper.HypothesisA 0.051 := stable
  exact ⟨h8,seriesConverges,stable,hA,Erdos366Paper.theorem_1_1 hA scan⟩

end
end Erdos366.Skeleton.Neutral
