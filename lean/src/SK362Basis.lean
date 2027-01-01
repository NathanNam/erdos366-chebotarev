import SK362Linear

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 2000000
variable {I J K : Type} [Field K] [Fintype J]
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
variable {V : Type} [AddCommGroup V] [Module K V] [Fintype I]

variable {D : Type} [Fintype D]
theorem basis362 {old : I → V} {new : D → V}
    (A : RowBasis K old new) (e : J ≃ D) (B : V →ₗ[K] V)
    (r : J → V →ₗ[K] K) (h : genericDet (B ∘ old) (e.trans A.reindex) r ≠ 0) :
    (Matrix.of fun i j => r j (B (new (e i)))).det ≠ 0 := by
  let H := A.change.submatrix e id
  refine change362 (B ∘ old) (fun i => B (new (e i))) (e.trans A.reindex) r H ?_ ?_ h
  · change ((A.change.submatrix id A.reindex).submatrix e e).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact A.nonzero
  intro i
  rw [A.coordinates,map_sum]
  exact sum_congr rfl (fun a _ => map_smul B _ _)

theorem member362 {old : I → V} {new : J → V}
    (A : RowBasis K old new) (B : V →ₗ[K] V) (i : J) :
    B (new i) ∈ Submodule.span K (Set.range (B ∘ old)) := by
  rw [A.coordinates,map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.basis362
#print axioms Erdos366.Skeleton.Neutral.member362
