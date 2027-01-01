import SK252End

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


/-- An embedding chosen at a place of the signal field extends to the
whole coefficient closure without changing any descended coefficient. -/
theorem extend254 {K : Type} [Field K] [NumberField K]
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F]
    (σ : F →+* ℂ) : ∃ τ : AlgebraicClosure K →+* ℂ, τ.comp F.val.toRingHom = σ := by
  let := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact Emb.exists_comp_eq F.val.toRingHom σ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extend254
