import SK229End
import SK212End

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


open Finset
open scoped BigOperators
variable {C : Type} [Fintype C] (r : Readings E C G)
omit [IsGalois ℚ E]

/-- A common offset on the actual (possibly nonconstant) starting floors. -/
def depth245 (u : ℝ) (i : Fin r.A × C) : ℝ := r.floor i.1 + u

/-- The factor compensates for averaging over columns as well as rows. -/
def price245 (w : Fin r.A × C → ℝ) (i : Fin r.A × C) : ℝ :=
  Fintype.card C * w i

theorem real245 (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (l : ℕ) (c u : ℝ) :
    value228 r sys pr l (1 : Matrix C C (𝓞 E)) c (depth245 r u) =
      shiftCost187 r sys pr l u - c := rfl

theorem affine245 (w : Fin r.A × C → ℝ) (u : ℝ) :
    linear203 (price245 r w) 0 (depth245 r u) =
      linear203 (price245 r w) 0 (depth245 r 0) + u * (𝔼 i, price245 r w i) := by
  simp only [linear203,depth245,add_zero,zero_add,add_mul,expect_add_distrib,mul_expect]

theorem constant245 (w : Fin r.A × C → ℝ) (u : ℝ) :
    linear203 (price245 r w) 0 (fun _ => u) = u * (𝔼 i, price245 r w i) := by
  rw [linear203,zero_add,mul_expect]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.depth245
#print axioms Erdos366.Skeleton.Neutral.price245
#print axioms Erdos366.Skeleton.Neutral.real245
#print axioms Erdos366.Skeleton.Neutral.affine245
#print axioms Erdos366.Skeleton.Neutral.constant245
