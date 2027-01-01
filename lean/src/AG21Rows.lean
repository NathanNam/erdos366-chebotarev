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

variable (π : Layout m k r) {S : Type} [CommRing S] (B : Mat k S)

theorem block_left (i : Fin m) :
    block π B (left π i) = Pi.single (left π i) 1 := by
  funext j
  obtain ⟨a,rfl⟩ := π.surjective j
  unfold left
  rw [block_entry]
  cases a <;> simp [Pi.single_apply,Matrix.one_apply,eq_comm]

theorem block_right (j : Fin k) :
    block π B (right π j) = pad π (B j) := by
  funext a
  rcases cover_axes π a with ⟨i,rfl⟩ | ⟨l,rfl⟩
  · rw [pad,join_left]
    exact block_entry π B (.inr j) (.inl i)
  · rw [pad,join_right]
    exact block_entry π B (.inr j) (.inr l)

def outerRows (B : Mat k S) (j : Fin k) := pad π (B j)

omit [NumberField E] in
theorem outer_vanish (M : Mat k (𝓞 E)) (j : Fin k) :
    Primary.Outer (left π) (outerRows π M j) := pad_outer π _

end
end Erdos366.BlockFlag
