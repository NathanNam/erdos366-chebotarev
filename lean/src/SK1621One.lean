import SK1620End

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


open scoped NumberField
def commonId1621 (K : Type) [Field K] (C D : Type) :
    Matrix (C ⊕ D) (C ⊕ D) (𝓞 K) := 1

theorem commonOne1621 (K : Type) [Field K] (C D : Type) [DecidableEq (C ⊕ D)] :
    commonId1621 K C D = (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 K)) := by
  ext i j
  unfold commonId1621
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.commonId1621
#print axioms Erdos366.Skeleton.Neutral.commonOne1621
