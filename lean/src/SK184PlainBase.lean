import SK184PlainSplit
import SK174Capacity

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
open WindowPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable [IsGalois ℚ E] (b : Stage d) (U : ℝ) (a : Plan d G) (l : ℕ)

/-- This is the fixed all-tap summand B of the replacement test. -/
def fixed184 : Test E (first d a).env :=
  (first d a).background + prefixes (first d a) b.pr l +
    ground (first d a) + outer184 d b U a

theorem fixedTaps184 : (fixed184 d b U a l).Taps := by
  simp only [fixed184, prefixes, ground, outer184, Test.Taps, Test.all_add,
    Test.all_sum, Test.all_tap, implies_true, and_true]
  exact backgroundTaps89 d a (onX d)

theorem fixedMarkers184 : plain184 d b U a l = fixed184 d b U a l + (first d a).markers := by
  unfold plain184 fixed184 base
  ac_rfl

theorem commonPart184 (V : Test E (first d a).env) :
    plain184 d b U a l ≤ fixed184 d b U a l + (first d a).markers + V := by
  rw [fixedMarkers184]
  exact le_iff_exists_add.mpr ⟨V,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed184
#print axioms Erdos366.Skeleton.Neutral.fixedTaps184
#print axioms Erdos366.Skeleton.Neutral.fixedMarkers184
#print axioms Erdos366.Skeleton.Neutral.commonPart184
