import SK1613End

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


open scoped NumberField
omit [IsGalois ℚ E] [NumberField E]

def ident1615 (K : Type) [Field K] (T : Type) : Matrix T T (𝓞 K) := 1

theorem identEq1615 (K : Type) [Field K] (T : Type) [DecidableEq T] :
    ident1615 K T = (1 : Matrix T T (𝓞 K)) := by
  ext i j
  unfold ident1615
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ident1615
#print axioms Erdos366.Skeleton.Neutral.identEq1615
