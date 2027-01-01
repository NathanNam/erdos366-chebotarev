import SK282Actual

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


/-- Complex conjugation induces the same pairing for either
representative of one infinite place. -/
theorem partner284 (φ ψ : E →+* ℂ) (h : ∀ x, ‖φ x‖ = ‖ψ x‖) :
    partner φ = partner ψ := by
  have he : InfinitePlace.mk φ = InfinitePlace.mk ψ := InfinitePlace.ext _ _ h
  rcases InfinitePlace.mk_eq_iff.mp he with rfl | rfl
  · rfl
  funext g
  ext x
  apply (ComplexEmbedding.conjugate φ).injective
  rw [partner_spec (ComplexEmbedding.conjugate φ),ComplexEmbedding.conjugate_coe_eq,
    partner_spec]
  simp only [ComplexEmbedding.conjugate_coe_eq]

/-- For fixed labels the paired condition depends only on the place. -/
theorem labels284 (g b : Gal(E/ℚ)) (φ ψ : E →+* ℂ) (h : ∀ x, ‖φ x‖ = ‖ψ x‖) :
    (g = partner φ b) = (g = partner ψ b) := by
  rw [partner284 φ ψ h]

/-- The two branches may encode a cost, a slot shift, or a coefficient. -/
theorem indicator284 {Y : Type*} (g b : Gal(E/ℚ)) (φ ψ : E →+* ℂ)
    (h : ∀ x, ‖φ x‖ = ‖ψ x‖) (u v : Y) :
    (if g = partner φ b then u else v) = (if g = partner ψ b then u else v) := by
  simp only [partner284 φ ψ h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.partner284
#print axioms Erdos366.Skeleton.Neutral.labels284
#print axioms Erdos366.Skeleton.Neutral.indicator284
