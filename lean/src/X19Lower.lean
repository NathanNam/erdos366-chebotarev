import X19Kernels
import X19Master
import X19Scalar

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

variable {m : ℕ} (t : Fin m → Tilt v.resPrime)
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)

def low (j : Fin m) :=
  block B I (show nu v.resPrime (t j) ∈ Icc 0 (ceiling v.resPrime (l+1) d) from
    ⟨height_nonneg _ _,(hle j).trans he.2⟩)

theorem lower_diagonal (E : Type) [Field E] [NumberField E] (hx : x ≠ 0)
    (ht : ∀ j, t j ≠ 0) (b : Plane) :
    (matrixCut (checked_model B I he hx)
      (tapMatrix (LinearEquiv.refl _ _ : Coordinates v.resPrime E m) t) b).pull b
      (expand Z E (l+1) m) =
        Probe.pi (fun j => (multi Z E (low B I t he hle j)).raw.shift b) := by
  rw [tap_diagonal,matrix_diagonal,← expand_at]
  have hc (j : Fin m × Over.Ix E) :
      (chooseRep (ordinary Z (l+1) d)).ker (L62.bracket v.resPrime (t j.1)) (block B I he) =
      low B I t he hle j.1 := bracket_kernel B I he _ (ht _) (hle _)
  simp_rw [hc]

end
end Erdos366.Diagonal
