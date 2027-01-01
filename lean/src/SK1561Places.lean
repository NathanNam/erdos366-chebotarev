import SK1561Abstract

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.Action Erdos366
open IsDedekindDomain
set_option maxRecDepth 5500
set_option maxHeartbeats 420000
variable (v : FinPlace E)

omit [IsGalois ℚ E] in
theorem apart1561 (sp : Split E v.resPrime.val) :
    Function.Injective (fun g : Gal(E/ℚ) => Tile.place (branch1561 v g)) := by
  exact abstract1561 v.resPrime sp (incl v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.apart1561
