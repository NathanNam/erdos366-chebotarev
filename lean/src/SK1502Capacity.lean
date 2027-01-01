import SK1502Data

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


open Erdos366.RegisterGate Erdos366.ShadowGate Erdos366.UniformStep
open scoped BigOperators NumberField
set_option maxRecDepth 19000

variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d)

omit [IsGalois ℚ E] in
theorem capacity1502 :
    (∑ j, Erdos366.RegisterGate.capacity (batch G) p.tag (pad G) (entries1502 d p e i j)) =
      marks1500 d p e i := by
  have hsized (s : ℝ) (hs : 0 < s) (U : Labels E L) :
      Erdos366.RegisterGate.capacity (batch G) p.tag (pad G) (list1502 G s hs U) =
      capWindows d p s hs U * (batch G : ℝ) := by
    unfold Erdos366.RegisterGate.capacity list1502 capWindows
    rw [List.map_map, Finset.sum_map_toList, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [expandedSize231]
    simp only [Function.comp_apply, scalarCost, entry1502, marker, pad,
      Erdos366.Skeleton.Calibration.logSize, mul_div_mul_left _ _ hs.ne']
    ring
  unfold marks1500
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [add_mul, ← hsized, ← hsized]
  unfold entries1502 Erdos366.RegisterGate.capacity
  rw [List.map_append, List.sum_append]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.capacity1502
