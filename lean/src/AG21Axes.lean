import AF21Portal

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

abbrev Layout (m k r : ℕ) := (Fin m ⊕ Fin k) ≃ Fin r

variable (π : Layout m k r)

def left (i : Fin m) := π (.inl i)
def right (j : Fin k) := π (.inr j)

theorem left_inj : Function.Injective (left π) :=
  π.injective.comp Sum.inl_injective

theorem right_inj : Function.Injective (right π) :=
  π.injective.comp Sum.inr_injective

theorem crossed (i : Fin m) (j : Fin k) : left π i ≠ right π j := by
  intro e
  cases π.injective e

theorem cover_axes (a : Fin r) : (∃ i, a = left π i) ∨ ∃ j, a = right π j := by
  obtain ⟨i|j,rfl⟩ := π.surjective a
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

variable {S : Type}

def join (x : Fin m → S) (y : Fin k → S) (a : Fin r) := Sum.elim x y (π.symm a)

theorem join_left (x : Fin m → S) (y : Fin k → S) (i : Fin m) :
    join π x y (left π i) = x i := by simp [join,left]

theorem join_right (x : Fin m → S) (y : Fin k → S) (j : Fin k) :
    join π x y (right π j) = y j := by simp [join,right]

def pad [Zero S] (y : Fin k → S) := join π 0 y

omit [NumberField E] in
theorem pad_outer (y : Fin k → 𝓞 E) : Outer (left π) (pad π y) :=
  fun i => join_left π _ _ i

end
end Erdos366.BlockFlag
