import SK198ContactPoint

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


open Erdos366.Fibres
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)

/-- Dummy positions contribute zero at every finite place. -/
theorem noPad198 (a : Coord n S ⊕ Coord n S) :
    fullContactAt (d.mesh.z 0) d.mesh.M v (rowProfile198 d (.inr a)) = 0 := by
  simp [rowProfile198,fullContactAt,fullFn,fullTotal]

/-- The contact correction in the comparison at one stage is the
packet contact exactly. This needs no restrictions on the reading order,
coefficients, shifts or multiplicities of the stage. -/
theorem contact198 : contacts182 d b p v = packetContactAt d p v := by
  unfold contacts182 contact_total
  rw [← Equiv.sum_comp b.xOrd]
  change (∑ a : Padded d, Erdos366.Scalar.contacts (rowBands198 d b a v.val)
    (Erdos366.SplitDigits.incl v.val) (rowG198 d b a) (rowN198 d b a) (rowPieces198 d b a v.val)) = _
  simp_rw [rowContact198 d b _ p v]
  rw [Fintype.sum_sum_type]
  simp only [noPad198,Finset.sum_const_zero,add_zero]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noPad198
#print axioms Erdos366.Skeleton.Neutral.contact198
