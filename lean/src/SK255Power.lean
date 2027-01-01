import SK252End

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


open Finset
variable {L : PriceModel} {I X : Type} [Fintype I]

theorem sameSite255 (a : Plane) (M : I → Leg L X) :
    (∑ i, M i).atSite a = ∑ i, (M i).atSite a := by
  let H : Leg L X →+ Body L X := {
    toFun := fun A => A.atSite a
    map_zero' := Leg.atSite_zero _
    map_add' := fun A B => Leg.atSite_add A B a }
  exact map_sum H M _

variable [Finite X]
theorem signals255 (L : PriceModel) (y : I → X → L.K)
    (hy : ∀ i x, L.av (y i x) ≤ 1) :
    (∑ i, Leg.power L (y i)).Closed ∧ ∀ i, y i ∈ (∑ j, Leg.power L (y j)).space := by
  refine ⟨Leg.Closed.sum (fun i _ => Leg.closed_power _ _),?_⟩
  intro i
  have he : Leg.power L (y i) ≤ ∑ j, Leg.power L (y j) :=
    Finset.single_le_sum (fun j _ => Leg.nonneg (Leg.power L (y j))) (Finset.mem_univ i)
  exact he (Leg.mem_power (L := L) (hy i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sameSite255
#print axioms Erdos366.Skeleton.Neutral.signals255
