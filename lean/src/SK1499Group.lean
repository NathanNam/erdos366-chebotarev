import SK1497End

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

open WindowPrice
variable (p : Plan d G) {I J : Type} [Fintype I] [Fintype J]
    (e : Fin p.A × Alphabet d ≃ I × J)

abbrev atom1499 (i : I) (j : J) :=
  p.pkt (e.symm (i,j)).1 (e.symm (i,j)).2

abbrev points1499 (i : I) := ∀ j : J, (atom1499 d p e i j).Ω

def small1499 (i : I) : Env (points1499 d p e i) :=
  Env.pi (fun j => (atom1499 d p e i j).env)

def cut1499 (i : I) : (XZ d p).Ω → points1499 d p e i :=
  fun z j => z (e.symm (i,j))

omit [IsGalois ℚ E] [Fintype I] in
theorem cutLocal1499 (i : I) :
    (XZ d p).env.Local (small1499 d p e i) (cut1499 d p e i) :=
  fun _ _ _ he j => he (e.symm (i,j))

def pull1499 (i : I) : Test E (small1499 d p e i) →+ Test E (XZ d p).env :=
  Test.pull (cutLocal1499 d p e i)

def atomPull1499 (i : I) (j : J) :
    Test E (atom1499 d p e i j).env →+ Test E (small1499 d p e i) :=
  Test.pull (f := fun w => w j) (fun _ _ _ he => he j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atom1499
#print axioms Erdos366.Skeleton.Neutral.points1499
#print axioms Erdos366.Skeleton.Neutral.small1499
#print axioms Erdos366.Skeleton.Neutral.cut1499
#print axioms Erdos366.Skeleton.Neutral.cutLocal1499
#print axioms Erdos366.Skeleton.Neutral.pull1499
#print axioms Erdos366.Skeleton.Neutral.atomPull1499
