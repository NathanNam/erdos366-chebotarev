import SK1722End
import SK1731End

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
variable {U : Type*} [SemilatticeSup U] [OrderBot U]

theorem supFin1739 {I : Type*} [Fintype I] (Q : I → U) :
    univ.sup Q = univ.sup (Q ∘ (Fintype.equivFin I).symm) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f:=Q ∘ (Fintype.equivFin I).symm)
      (mem_univ ((Fintype.equivFin I) i))
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
  · refine Finset.sup_le fun i _ => ?_
    exact Finset.le_sup (f:=Q) (mem_univ ((Fintype.equivFin I).symm i))

theorem supSigma1739 {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    (Q : (Σ j, I j) → U) :
    univ.sup Q = univ.sup (fun x : Σ j, Fin (Fintype.card (I j)) =>
      Q ⟨x.1,(Fintype.equivFin (I x.1)).symm x.2⟩) := by
  let R := fun x : Σ j, Fin (Fintype.card (I j)) => Q ⟨x.1,(Fintype.equivFin (I x.1)).symm x.2⟩
  apply le_antisymm
  · refine Finset.sup_le fun ⟨j,i⟩ _ => ?_
    have h := Finset.le_sup (f:=R) (mem_univ ⟨j,(Fintype.equivFin (I j)) i⟩)
    simpa only [R, Equiv.symm_apply_apply] using h
  · refine Finset.sup_le fun ⟨j,i⟩ _ => ?_
    exact Finset.le_sup (f:=Q) (mem_univ (⟨j,(Fintype.equivFin (I j)).symm i⟩ : Σ j, I j))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supFin1739
#print axioms Erdos366.Skeleton.Neutral.supSigma1739
