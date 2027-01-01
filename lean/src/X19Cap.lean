import X19Scale
import W19Source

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

variable {s : Type} [Fintype s] {p : Nat.Primes} {z : Tilt p} {n : ℕ}
    {B : Coeff u (prism p).A X} {F : BProbe L I X} {w : ℝ}
    (H : Drop.Model B F z n w)

theorem cut_floor (M : Matrix r s (prism p).A) (b : Plane) :
    Probe.tap b ≤ matrixCut H M b := by
  rw [matrixCut,moved]
  conv_lhs => rw [← zero_add b,← Probe.shift_tap]
  exact Probe.shift_le_shift_iff.mpr (cutBy H _).floor

theorem rows_floor {δ : Type} (C : δ → Matrix s s (prism p).A)
    (A : δ → Matrix s r (prism p).A)
    (b : Plane) (G : Probe L I (V r X)) (hg : Probe.tap b ≤ G) (rows : List δ) :
    Probe.tap b ≤ addRows H C A b G rows := by
  induction rows with
  | nil => exact hg
  | cons j l ih => exact le_sup_of_le_left ih

end
end Erdos366.Diagonal
