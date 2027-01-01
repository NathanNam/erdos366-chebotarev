import SK1145End
import SK1125End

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


open Erdos366.Noise
open scoped ComplexConjugate
set_option maxHeartbeats 2000000
set_option maxRecDepth 55000
variable {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [NumberField F] [IsGalois ℚ F] (ι : K →+* F) (τ : F →+* ℂ)

theorem restrict1185 (z : K) :
    conjugator τ (ι z) = ι (conjugator (τ.comp ι) z) := by
  apply τ.injective
  exact (conjugator_spec τ (ι z)).trans (conjugator_spec (τ.comp ι) z).symm

variable (P : Finset Nat.Primes) (b : ℕ) (w : P → F)
    (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))

include hw in
theorem noise1185 (x : letters996 P b) :
    conjugator τ (word1135 P b w x) = (word1135 P b w x)⁻¹ := by
  obtain ⟨k,hk,he⟩ := torsion1145 P b w hw x
  have hs : ‖τ (word1135 P b w x)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,he,map_one]) hk.ne'
  apply τ.injective
  rw [conjugator_spec,map_inv₀,Complex.inv_eq_conj hs]
  rfl

include hw in
theorem mirror1185 (z : K) (x : letters996 P b) :
    conjugator τ (ι z + word1135 P b w x) =
      ι (conjugator (τ.comp ι) z) + (word1135 P b w x)⁻¹ := by
  rw [map_add,restrict1185,noise1185 τ P b w hw]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restrict1185
#print axioms Erdos366.Skeleton.Neutral.noise1185
#print axioms Erdos366.Skeleton.Neutral.mirror1185
