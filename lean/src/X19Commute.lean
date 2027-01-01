import X19Scale

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]

theorem commute (b : Plane) (P : ℕ) (Q : Probe L I X) (e : ∀ i, Y i →+ X i) :
    (Q.pull b (times X P)).pull b e = (Q.pull b e).pull b (times Y P) := by
  apply pull_square
  exact Eventually.of_forall fun i y => (map_nsmul (e i) P y).symm

end
end Erdos366.Diagonal
