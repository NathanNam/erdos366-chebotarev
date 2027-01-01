import H68Source

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

abbrev Out (Z : ScaledModel v κ) (L : ℕ) (i : Z.ι) := Red (p^L) (Z.R i)

def lowerWin (Z : ScaledModel v κ) (I : Sector) (L : ℕ) (f : ℝ → ℝ) :
    Probe Z.series I (Out Z L) :=
  (Z.win I .id 0 (fun z => f (z/κ))).push (fun _ => (Red.mk (p^L)).toAddMonoidHom)

def firstWin (Z : ScaledModel v κ) (I : Sector) (L : ℕ) (f : ℝ → ℝ)
    (φ : ∀ i, ModO E (p^L) →+ Out Z L i) :=
  (lowerWin Z I L f).pull 0 φ

end
end Erdos366.First
