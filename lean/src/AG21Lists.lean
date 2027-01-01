import AG21Rows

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

variable (π : Layout m k r) (t : ℝ) (w : Fin k → ℝ)

def weights : Fin r → ℝ := join π (fun _ => t) w

theorem weight_range (ht : 0 ≤ t) (hw : ∀ j, 0 ≤ w j) (hle : ∀ j, w j ≤ t)
    (a : Fin r) : 0 ≤ weights π t w a ∧ weights π t w a ≤ t := by
  rcases cover_axes π a with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [weights,join_left]
    exact ⟨ht,le_rfl⟩
  · rw [weights,join_right]
    exact ⟨hw j,hle j⟩

open OAI.NumberTheory.Beal.ProbeCalculus

omit [NumberField E] in
theorem weighted_lists (M : Mat k (𝓞 E)) (b : ℝ) :
    Lists (left π) (outerRows π M) (fun j => up (b + w j)) Finset.univ.toList
      (block π M) (fun j => up (b + weights π t w j)) (up (b+t)) Finset.univ.toList := by
  have h₁ (i : Fin m) : block π M (left π i) = axis E (left π) i :=
    block_left π M i
  have h₂ (i : Fin m) : up (b + weights π t w (left π i)) = up (b+t) := by
    rw [weights,join_left]
  have h₃ (j : Fin k) : up (b + weights π t w (right π j)) = up (b+w j) := by
    rw [weights,join_right]
  refine ⟨?_,fun i _ => ⟨left π i,h₁ i,h₂ i⟩,
    fun j _ => ⟨right π j,block_right π M j,h₃ j⟩⟩
  intro a
  rcases cover_axes π a with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact Or.inl ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),h₁ i,h₂ i⟩
  · exact Or.inr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ _),block_right π M j,h₃ j⟩

end
end Erdos366.BlockFlag
