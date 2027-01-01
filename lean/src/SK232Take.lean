import SK228End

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



open WindowPrice
open scoped BigOperators
variable (p : Plan d G) {C D Y I : Type} [Fintype C] [Fintype D] [Fintype Y] [Fintype I]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)

def take232 (f : C → Y) (w : (restrictTo d p j).Ω) :
    (restrictTo d p (j ∘ f)).Ω := fun i => w (i.1, f i.2)

omit [IsGalois ℚ E] in
theorem local232 (f : C → Y) :
    (restrictTo d p j).env.Local (restrictTo d p (j ∘ f)).env (take232 d p j f) :=
  fun _ _ _ h i => h (i.1,f i.2)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.take232
#print axioms Erdos366.Skeleton.Neutral.local232
