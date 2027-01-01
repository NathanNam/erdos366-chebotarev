import X19Expand
import X19Tensor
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

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {s : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector) {x : Tilt v.resPrime}

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot v.resPrime E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism v.resPrime).R E)
    (F : Coordinates v.resPrime E m) (t : Fin m → Tilt v.resPrime)

omit [Fintype ι] in
/-- The pulled generator cut is the actual jet at this aligned slot.
This also applies at order zero. -/
theorem generator_jet (hx : x ≠ 0)
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (b : Plane) (i : ι) :
    (matrixCut (checked_model B I he hx) (idealMatrix τ q i) b).pull b
      (Diagonal.single Z E (l+1)) =
      (jetProbe B I (τ i).1 (τ i).2 (q i) he).raw.shift b := by
  rw [matrixCut,moved,cut_range,pull_shift_zero,← BProbe.raw_pull]
  have hs := Eventually.of_forall (f := Z.U.toFilter) (single_onto Z E (l+1))
  rw [idealMatrix,correction_pull _ _ _ _ hs (tensor_action Z (l+1) d ((parameter τ i)^(q i))),
      single_master]
  rfl

end
end Erdos366.Diagonal
