import SK1817End
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Fin.Basic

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


@[instance_reducible]
def digitGroup1821 (m : Section1817 E) : AddCommGroup m.A := by
  have : NeZero (Fintype.card m.A) := ⟨Fintype.card_ne_zero⟩
  exact (Fintype.equivFin m.A).addCommGroup

attribute [instance] digitGroup1821

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.digitGroup1821
