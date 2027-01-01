import AG21Axes
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block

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

abbrev Mat (k : ℕ) (S : Type) := Matrix (Fin k) (Fin k) S

variable (π : Layout m k r) {S T : Type} [CommRing S] [CommRing T]

/-- Put the literal flag matrix, not its inverse, on the outer block. -/
def block (B : Mat k S) : Mat r S :=
  Matrix.reindexRingEquiv S π (Matrix.fromBlocks 1 0 0 B)

theorem block_one : block π (1 : Mat k S) = 1 := by
  rw [block,Matrix.fromBlocks_one,map_one]

theorem block_mul (B C : Mat k S) :
    block π (B*C) = block π B * block π C := by
  unfold block
  rw [← map_mul,Matrix.fromBlocks_multiply]
  simp

theorem block_entry (B : Mat k S) (i j : Fin m ⊕ Fin k) :
    block π B (π i) (π j) =
      Matrix.fromBlocks (1 : Mat m S) 0 0 B i j := by
  unfold block
  rw [Matrix.coe_reindexRingEquiv]
  simp [Matrix.reindex_apply]

theorem block_map (B : Mat k S) (φ : S →+* T) :
    (block π B).map φ = block π (B.map φ) := by
  ext i j
  obtain ⟨a,rfl⟩ := π.surjective i
  obtain ⟨b,rfl⟩ := π.surjective j
  rw [Matrix.map_apply,block_entry,block_entry]
  cases a <;> cases b <;> simp [Matrix.one_apply]

theorem block_unit (B : Mat k S) (hB : IsUnit B) : IsUnit (block π B) := by
  obtain ⟨b,rfl⟩ := hB
  exact ⟨⟨block π b.val,block π (↑b⁻¹),
    by rw [← block_mul,Units.mul_inv,block_one],
    by rw [← block_mul,Units.inv_mul,block_one]⟩,rfl⟩

end
end Erdos366.BlockFlag
