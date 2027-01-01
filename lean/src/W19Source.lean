import W19Piece

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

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
    (B : Frame Z (l+1) d s) (I : Sector)
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot v.resPrime E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism v.resPrime).R E)
    (F : Coordinates v.resPrime E m) (u : Fin m → Tilt v.resPrime)
    (x : Tilt v.resPrime)

/-- Spectral 8030–8062 at the common floor of a checked arithmetic frame.
The tap uses the actual inverse flag and diagonal matrix. Each ideal
matrix is pulled back by its own scaled row. No rank condition. -/
theorem frame_increment (hx : x ≠ 0)
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hL : enough τ q x (l+1)) (b : Plane) (rows : List ι) (hr : ∀ i, i ∈ rows) :
    let H := checked_model B I he hx
    let G := matrixCut H (tapMatrix F u) b
    (addRows H (idealMatrix τ q) (testMatrix P a) b G rows).cap b - G.cap b =
      BProbe.scale Z.U I ((nu v.resPrime x * ∑ i, (q i : ℝ) -
        finiteCost τ q P a F u x) * width s) :=
  piece_increment (checked_model B I he hx) τ q P a F u hL b rows hr

end
end Erdos366.FrameCost
