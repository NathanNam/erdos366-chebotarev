import SK1092End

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


open Finset Cone.Proof
attribute [local instance] Cone.costs
variable {X : Type} [Finite X] {L : PriceModel}
    (A : Env X) (c : Body L X)
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

variable {D : Type} [Fintype D] {Y : D → Type}
    (a : D → ℝ) (z : ∀ i, X → Y i)

def include1093 := c + ∑ i, Body.tap L (up (a i)) (z i)

theorem hold1093 (i : D) :
    include1093 c a z + Body.tap L (up (a i)) (z i) = include1093 c a z := by
  unfold include1093
  rw [← sum_erase_add _ (fun i => Body.tap L (up (a i)) (z i)) (mem_univ i)]
  simp only [add_assoc,Body.tap_add_self]

theorem preserve1093
    (hf : ∀ i (q : Body L X), (c + q + Body.tap L (up (a i)) (z i)).cost A = (c + q).cost A)
    (q : Body L X) :
    (include1093 c a z + q).cost A = (c + q).cost A := by
  rw [include1093,add_right_comm]
  generalize (univ : Finset D) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm (Body.tap _ _ _),← add_assoc,add_assoc c q,
      hf,← add_assoc]
    exact ih

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.include1093
#print axioms Erdos366.Skeleton.Neutral.hold1093
#print axioms Erdos366.Skeleton.Neutral.preserve1093
