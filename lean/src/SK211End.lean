import SK211Read
import SK211Heights
import SK202Apply
import SK198End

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


/-- The original positive-scale supply, with the same order of all
quantifiers. The grouped law is not needed to supply these readings. -/
theorem supply211 : supply202 := by
  intro K _ _ _ _ x y _ m _ _ I J M _ _ _ D _ b hb
  filter_upwards [heights211 D b] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hu
  intro hh sys q hc _
  filter_upwards [hu hh sys q hc] with G hG
  intro hr l _ _
  exact resonances211 D b t U (q G) l hb (hG hr).1 (hG hr).2.2

example : supply202 := supply211

theorem selected211 (hr : ShortRows.shortRows86) : selected88 :=
  selected202 hr supply211

theorem upward4Rows (hc : selected74) (hr : ShortRows.shortRows86)
    (ho : EachStage (@Old)) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution :=
  upward4Selected hc (selected211 hr) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply211
#print axioms Erdos366.Skeleton.Neutral.selected211
#print axioms Erdos366.Skeleton.Neutral.upward4Rows
