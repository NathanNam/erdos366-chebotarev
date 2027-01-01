import SK1808End
import Mathlib.NumberTheory.NumberField.Norm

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
open IntermediateField
set_option maxHeartbeats 800000

def classInput1809 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H)
      (art : ClassGroup (𝓞 K) ≃* Gal(H/K)), trivialImage1806 art

theorem close1809 (H : Type) [Field H] [NumberField H] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F), Nonempty (H →+* F) := by
  let F := normalClosure ℚ H (AlgebraicClosure ℚ)
  have nf : NumberField F := ⟨⟩
  have gal : IsGalois ℚ F := { to_normal := normalClosure.normal ℚ H (AlgebraicClosure ℚ) }
  let i : H →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let j : H →ₐ[ℚ] F := (normalClosure.algHomEquiv ℚ H (AlgebraicClosure ℚ)).symm i
  exact ⟨F,inferInstance,nf,gal,⟨j.toRingHom⟩⟩

theorem tower1809 (h : classInput1809) : tower1808 := by
  intro K _ _ _ hi
  obtain ⟨H,_,_,_,art,identity⟩ := h K hi
  obtain ⟨F,f,n,g,⟨j⟩⟩ := close1809 H
  exact ⟨H,inferInstance,inferInstance,inferInstance,F,f,n,g,j,art,identity⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.classInput1809
#print axioms Erdos366.Skeleton.Neutral.close1809
#print axioms Erdos366.Skeleton.Neutral.tower1809
