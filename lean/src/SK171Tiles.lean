import SK170End
import AB20End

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

variable (i : ↥d.positiveMass)

/-- A separate label for each positive mesh cell of one letter. -/
abbrev PriorTile := {z : Gal(E/ℚ) × Fin d.mesh.N //
    0 < counts d.marked i.val z.1 (d.mesh.z z.2.val)}

def tileAut (j : PriorTile d i) := j.val.1

def tileOrder (j : PriorTile d i) :=
  counts d.marked i.val j.val.1 (d.mesh.z j.val.2.val)

def tileBands (p' : Nat.Primes) : Erdos366.Cells.Family p' (PriorTile d i) where
  active j := Set.Ico (d.mesh.z j.val.2.val) (d.mesh.z (j.val.2.val+1))
  band j := OAI.NumberTheory.Beal.Profile.isBand_Ico
    (d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn (Nat.zero_le _)
      j.val.2.isLt.le (Nat.zero_le _))) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.PriorTile
#print axioms Erdos366.Skeleton.Neutral.tileAut
#print axioms Erdos366.Skeleton.Neutral.tileOrder
#print axioms Erdos366.Skeleton.Neutral.tileBands
