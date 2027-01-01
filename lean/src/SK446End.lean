import SK443End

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


open scoped ComplexConjugate
variable {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F]
    (ι : K →+* F) (φ : K →+* ℂ)

def mirror446 : K →+* F := ι.comp (conjugator φ).toRingHom

theorem place446 (τ : F →+* ℂ) (h : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι)) (k : K) :
    τ (mirror446 ι φ k) = conj (τ (ι k)) := by
  change (τ.comp ι) (conjugator φ k) = conj ((τ.comp ι) k)
  rcases InfinitePlace.mk_eq_iff.mp h with e | e
  · rw [← e, conjugator_spec, ComplexEmbedding.conjugate_coe_eq]
  · rw [← e, ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.conjugate_coe_eq,
      conjugator_spec, ComplexEmbedding.conjugate_coe_eq]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mirror446
#print axioms Erdos366.Skeleton.Neutral.place446
