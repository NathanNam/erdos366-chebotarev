import X19Source
import X19Interval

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

variable (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)

omit [Fintype ι] in
theorem joined_below (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0) (b : Plane) (rows : List ι) :
    let G := flagProbe B I F t he hle b
    let J := listProbe B I τ q a he b rows
    G ⊔ J.pull b (times (V (Fin m) (tensorRing E (T Z (l+1)))) P) ≤
      (copies (Fin m) (multi Z E (block B I he))).raw.shift b := by
  dsimp only
  rw [← join_on_input B I τ q P a F t he hle hx ht b rows,
    ← master_back Z E (l+1) m (block B I he) b]
  exact Probe.pull_mono _ (rows_below (checked_model B I he hx)
    (idealMatrix τ q) (testMatrix P a) (tapMatrix F t) b rows)

end
end Erdos366.Diagonal
