import SK249Table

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


open Erdos366.Skeleton.ShortRows
omit [IsGalois ℚ E]

/-- Inversion followed by right multiplication is a permutation of
the labels. The scalar target therefore has the same mass at every port. -/
theorem portTarget249 (D : Mesh) (i : S) (σ : Gal(E/ℚ)) (hD : partition d D) :
    target249 D (port249 d D i σ) = delta d (some i) := by
  rw [← meshMass183 d D i hD,target249,main183]
  apply congrArg (· / (Module.finrank ℚ E : ℝ))
  exact Fintype.sum_equiv ((Equiv.inv (Gal(E/ℚ))).trans (Equiv.mulRight σ))
    _ _ fun _ => rfl

/-- Both quotas select the same cell, including when none exists. -/
theorem portQuota249 (D : Mesh) (i : S) (σ : Gal(E/ℚ)) (s ρ : ℝ) :
    quota249 D (port249 d D i σ) s ρ = scalarQ183 d D i σ s ρ := rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.portTarget249
#print axioms Erdos366.Skeleton.Neutral.portQuota249
