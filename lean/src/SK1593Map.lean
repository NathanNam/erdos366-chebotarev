import SK1593Index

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


set_option maxHeartbeats 400000
variable {K I J J' V W : Type} [Field K] [Fintype I] [Fintype J] [Fintype J']
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def transport1593 {x : I → V} {y : J → V} (A : RowBasis K x y)
    (e : J' ≃ J) (B : V →ₗ[K] W) (hb : Function.Injective B) (z : J' → W)
    (hz : ∀ j, z j = B (y (e j))) :
    {D : RowBasis K (fun i => B (x i)) z // D.determinant = A.determinant} := by
  have equal : ((A.change.submatrix e id).submatrix id (e.trans A.reindex)).det =
      A.determinant := by
    change ((A.change.submatrix id A.reindex).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self]
    rfl
  refine ⟨⟨e.trans A.reindex,A.change.submatrix e id,?_,?_,fun h => A.determinant_ne (equal.symm.trans h)⟩,equal⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply Fintype.linearIndependent_iff.mp A.independent c
    apply hb
    rw [map_zero,map_sum]
    simp only [map_smul]
    exact h
  · intro j
    rw [hz,A.coordinates,map_sum]
    simp only [map_smul,Matrix.submatrix_apply,id_eq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transport1593
