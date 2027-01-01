import SK1593Form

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


open Global366.GainLink.Packet
open scoped BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
omit [IsGalois ℚ E]
variable (T : Type) [Fintype T]

def blank1593 : Presentation x y P (S ⊕ T) L n where
  mesh := d.mesh
  someRows := d.someRows
  twoLeaves := d.twoLeaves
  depth := d.depth
  positive := d.positive
  kraft := d.kraft
  marked := d.marked
  scalar := scalar1593 d T
  leafStep := d.leafStep
  scalarStep := by
    rintro (s|t)
    · exact d.scalarStep s
    · exact ⟨d.mesh.positive,d.mesh.increasing,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  rows := system1593 d T
  form := form1593 d T
  logInt := log1593 d T
  Λ := operatorConst (system1593 d T)
  bound := operator_bound _

theorem blankFields1593 :
    (blank1593 d T).mesh = d.mesh ∧ (blank1593 d T).marked = d.marked ∧
      (blank1593 d T).depth = d.depth ∧ (blank1593 d T).positiveMass = d.positiveMass :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem regular1593 (hd : d.Regular) : (blank1593 d T).Regular := by
  intro g m hm u hu
  exact congrArg (final1593 T) (hd g m hm u hu)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blank1593
#print axioms Erdos366.Skeleton.Neutral.blankFields1593
#print axioms Erdos366.Skeleton.Neutral.regular1593
