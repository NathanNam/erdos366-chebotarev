import SK1598Read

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
set_option maxHeartbeats 300000
variable (p : Plan d G) {C : Type} [Fintype C] (j : C → Alphabet d)
variable (r : Readings E C G) (b : Test E r.env)

def swap1598 : Readings E C G := {r with background := b}

omit [IsGalois ℚ E] in
theorem swapEq1598 :
    restrictTo d (separated1598 d p) j =
      swap1598 (restrictTo d p j) (restrictTo d (separated1598 d p) j).background := by
  simp only [swap1598,restrictTo,project,windows,now,separated1598,sharpPiece1598]
  rfl

omit [IsGalois ℚ E] in
theorem anchored1598 {Q : TestPrice E} {v : FinPlace E} {κ : ℝ} (hq : Q.At v κ) :
    ∀ T : Test E (restrictTo d p j).env,
    Q.cost ((show Test E (restrictTo d p j).env from (restrictTo d (separated1598 d p) j).background) + T) =
      Q.cost ((restrictTo d p j).background + T) := by
  intro T
  apply hq.cost_congr
  intro Z
  rw [Test.read_add, Test.read_add]
  have h := backgroundRead1598 d p Z j 1
  erw [Test.scale_one,Test.scale_one] at h
  exact congrArg (fun x => x ⊔ T.read Z) h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.swap1598
#print axioms Erdos366.Skeleton.Neutral.swapEq1598
#print axioms Erdos366.Skeleton.Neutral.anchored1598
