import AG21Matrix

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
open Erdos366.Primary Erdos366.Fibres Erdos366.Depth
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {m k r : ℕ}

variable {S T : Type} [CommRing S] [CommRing T]
  (π : Layout m k r) (φ : S →+* T) (B : Mat k S) (hB : IsUnit B)

theorem mapped_unit : ∀ _ : IsUnit B, IsUnit ((block π B).map φ) :=
  fun h => (block_unit π B h).map (φ.mapMatrix)

/-- In the local volume the equivalence acts from the flag coordinates
back to the original coordinates. Hence the inverse here. -/
def basis (A : Mat r T) (hA : IsUnit A) : Col T r ≃ₗ[T] Col T r :=
  (LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' (↑hA.unit⁻¹ : Mat r T))
    (by rw [← Matrix.toLin'_mul,show A * (↑hA.unit⁻¹ : Mat r T) = 1 from hA.unit.mul_inv,
        Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul,show (↑hA.unit⁻¹ : Mat r T) * A = 1 from hA.unit.inv_mul,
        Matrix.toLin'_one])).symm

def coordinates := basis ((block π B).map φ) (mapped_unit π φ B hB)

theorem basis_entries :
    LinearMap.toMatrix' (coordinates π φ B hB).symm.toLinearMap = (block π B).map φ := by
  change LinearMap.toMatrix' (Matrix.toLin' ((block π B).map φ)) = _
  simp

end
end Erdos366.BlockFlag
