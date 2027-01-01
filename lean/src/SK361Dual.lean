import SK357Panel
import SK354Matrix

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

theorem dual361 (U : Submodule K (I → K)) (C : I → ℕ) (p : J → ℕ)
    (z : J → I → K) (r : J → (I → K) →ₗ[K] K)
    (hz : ∀ i, z i ∈ U) (hs : ∀ i t, p i < C t → z i t = 0)
    (hr : ∀ i j, p i < p j → r j (z i) = 0)
    (hd : (Matrix.of fun i j => r j (z i)).det ≠ 0) (i : J) :
    ∃ a ∈ U, (∀ t, p i < C t → a t = 0) ∧
      ∀ j, r j a = if i = j then 1 else 0 := by
  let A : Matrix J J K := Matrix.of fun s t => r t (z s)
  let f := fun s => OrderDual.toDual (p s)
  have ht : A.BlockTriangular f := fun {s t} h => hr s t h
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  let := A.invertibleOfIsUnitDet hu
  have hv := Matrix.blockTriangular_inv_of_blockTriangular ht
  refine ⟨∑ j, A⁻¹ i j • z j, U.sum_mem (fun j _ => U.smul_mem _ (hz j)),?_,?_⟩
  · intro t h
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro j _
    rw [Pi.smul_apply,smul_eq_mul]
    rcases lt_or_ge (p i) (p j) with he|he
    · rw [hv (i:=i) (j:=j) he,zero_mul]
    · rw [hs j t (he.trans_lt h),mul_zero]
  intro j
  have hh := congrArg (fun B : Matrix J J K => B i j) (A.nonsing_inv_mul hu)
  simp only [Matrix.mul_apply,Matrix.one_apply] at hh
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  exact hh


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dual361
