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


open Erdos366.Hermite

/-- A closed leg containing the rational constants is a rational
subalgebra. Compute the Hermite coefficient in that subalgebra,
including the rational factors in the generator and truncation. -/
theorem hermiteClosed255 {I X : Type} [Fintype I] {L : PriceModel} [Algebra ℚ L.K]
    (M : Leg L X) (hM : M.Closed) (hq : ∀ q : ℚ, L.av (algebraMap ℚ L.K q) ≤ 1)
    (B : ℕ) (y : I → X → L.K) (Z : Matrix I I (X → L.K)) (k : I →₀ ℕ)
    (hy : ∀ i, y i ∈ M.space) (hz : ∀ i j, Z i j ∈ M.space) :
    hermiteR B y Z k ∈ M.space := by
  let A : Subalgebra ℚ (X → L.K) := {
    carrier := M.space
    add_mem' := M.space.add_mem
    mul_mem' := hM.mul_mem
    algebraMap_mem' := fun q => M.const_mem _ (hq q) }
  let u : I → A := fun i => ⟨y i, hy i⟩
  let V : Matrix I I A := Matrix.of fun i j => ⟨Z i j, hz i j⟩
  have he : A.val.toRingHom (hermiteR B u V k) = hermiteR B y Z k :=
    hermiteR_map A.val.toRingHom B u V k
  rw [← he]
  exact (hermiteR B u V k).property

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hermiteClosed255
