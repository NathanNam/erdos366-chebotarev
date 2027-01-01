import X19Lower
import X19Square
import X19Actions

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

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {s : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector) {x : Tilt v.resPrime}

variable {E : Type} [Field E] [NumberField E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot v.resPrime E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism v.resPrime).R E)
    (F : Coordinates v.resPrime E m) (t : Fin m → Tilt v.resPrime)

variable (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)

/-- Read lower masters on the coordinates of the forward flag. -/
def flagProbe (b : Plane) :=
  (Probe.pi (fun j => (multi Z E (low B I t he hle j)).raw.shift b)).pull b
    (forward Z (l+1) d F)

theorem pull_flag (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0) (b : Plane) :
    (matrixCut (checked_model B I he hx) (tapMatrix F t) b).pull b
      (expand Z E (l+1) m) = flagProbe B I F t he hle b := by
  rw [tap_pull,pull_square _ _ _ _ _ _ (forward_expand Z (l+1) d F),
    lower_diagonal B I t he hle E hx ht]
  rfl

end
end Erdos366.Diagonal
