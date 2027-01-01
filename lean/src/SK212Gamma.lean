import SK212GDet
import SK212Det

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


omit [IsGalois ℚ E] in
/-- For a basis over the ring of integers, the determinant terms over
all embeddings cancel. This includes zero-dimensional bases. -/
theorem gamma212 {C : Type} [Fintype C]
    (M : Matrix (Fin (Fintype.card C)) C (𝓞 E)) (hm : Function.Bijective M.mulVec)
    (s : C → ℝ) (hs : ∀ c, 0 < s c) :
    (∑ j, gamma M s (· < ·) j) = (Module.finrank ℚ E:ℝ) * ∑ c, Real.log (s c) := by
  let e := (Fintype.equivFin C).symm
  rw [gammaDet212 M e (detNonzero186 M e hm) s hs, unit212 M hm e, zero_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gamma212
