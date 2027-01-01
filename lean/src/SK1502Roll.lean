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


open Erdos366.BillIdentity Erdos366.RegisterGate Erdos366.ShadowGate
open Erdos366.UniformStep WindowPrice
open scoped BigOperators NumberField
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

variable {K X T : Type} [AddCommMonoid T]

theorem flatten1502 (l : List K) (f : K → List X) (g : X → T) :
    ((l.flatMap f).map g).sum = (l.map fun j => ((f j).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

omit [Fintype L] [IsGalois ℚ E] in
theorem expand1502 (N : ℕ) (R : List (Entry L E)) (F : Entry L E → Fin N → T) :
    ((expand N R).map fun z => F z.1 z.2).sum =
      (R.map fun r => ∑ b, F r b).sum := by
  rw [expand, flatten1502]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [List.map_map, Fin.sum_univ_def]
  rfl

theorem attached1502 (l : List K) (g : K → T) :
    (l.attach.map fun a => g a.val).sum = (l.map g).sum := by
  rw [List.attach_map_val]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flatten1502
#print axioms Erdos366.Skeleton.Neutral.expand1502
#print axioms Erdos366.Skeleton.Neutral.attached1502
