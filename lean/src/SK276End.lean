import SK276Tiles
import SK211End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal

theorem construct276 (hr : separate276) (h : supply202) : construction177 := by
  intro K _ _ _ hi x y hxy m hm he I J M _ _ _ D hD b hb
  filter_upwards [h K hi x y hxy m hm he I J M D hD b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  intro hh sys q hc hpf
  filter_upwards [hu hh sys q hc hpf,floors D q hc.2.1.1] with G hG hf
  intro hready l hl hle
  exact tiles276 D b t U (q G) l sys hr hi hxy hm he hD hb ht hf (hG hready l hl hle)

theorem selected276 (hr : separate276) (h : supply202) : selected88 :=
  consume177 (construct276 hr h)

theorem fromIntervals276 (hr : separate276) : selected88 :=
  selected276 hr supply211

/-- The same four inputs with the second one weakened via fromRows276. -/
theorem upward4Intervals (hc : selected74) (hr : separate276)
    (ho : EachStage (@Old)) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution :=
  upward4Selected hc (fromIntervals276 hr) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.construct276
#print axioms Erdos366.Skeleton.Neutral.selected276
#print axioms Erdos366.Skeleton.Neutral.fromIntervals276
#print axioms Erdos366.Skeleton.Neutral.upward4Intervals
