import SK182Mass
import SK182DetGraph
import SK182FlagBasis
import AM21End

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


open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.HeadBlock
open Erdos366.Leading Erdos366.SourceLists Erdos366.Fibres Erdos366.Cells
open OAI.NumberTheory.Beal.Jets MeasureTheory
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "A₀" => tileFamily178 d v.val.resPrime
local notation "g₀" => tag (v := v.val) e₀ (tileG182 d)
local notation "Y₀" => listData182 d b v.val e₀

def heads182 : ℝ :=
  ∑ j ∈ Finset.range (Fintype.card (Option S)), leadingVolume B ((prism v.val.resPrime).const E) R Y₀ j

def contacts182 : ℝ :=
  contact_total A₀ e₀ (tileG182 d) (tileQ182 d) (tilePos182 d b) (separate182 d b v.val)

/-- Exact residual of the normalized integral price. Only the leading
volumes and the scalar contact correction survive. -/
theorem residual182 (hd : d.Regular) (hb : padded d b) (t : Option S → ℝ) :
    (∑ j ∈ Finset.range (Fintype.card (Option S)),
      (offset182 d t j * sourceMass g₀ Y₀ j + leadingVolume B ((prism v.val.resPrime).const E) R Y₀ j)) -
      (∫ x in Set.Ioi (0:ℝ), original A₀ g₀ (tileQ182 d) (tilePos182 d b)
        (graphRows182 d b) Y₀ x) - contacts182 d b p v =
    overlap d b t p v + ((heads182 d b p v B R - graphVolume d b p v) -
      (contacts182 d b p v - packetContactAt d p v)) := by
  rw [Finset.sum_add_distrib, pivotMass182, detGraph182 d b hd hb p v]
  unfold heads182 overlap
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.heads182
#print axioms Erdos366.Skeleton.Neutral.contacts182
#print axioms Erdos366.Skeleton.Neutral.residual182
