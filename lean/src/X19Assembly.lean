import X19Read
import X19Scale
import X19Flag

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

def listProbe (b : Plane) (rows : List ι) :=
  rows.foldr (fun i R => R ⊔ ((jetProbe B I (τ i).1 (τ i).2 (q i) he).raw.shift b).pull b
    (readRow Z (l+1) d (a i))) (Probe.tap b)

omit [Fintype ι] in
theorem join_on_input (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0)
    (b : Plane) (rows : List ι) :
    let H := checked_model B I he hx
    (addRows H (idealMatrix τ q) (testMatrix P a) b (matrixCut H (tapMatrix F t) b) rows).pull b
        (expand Z E (l+1) m) =
      flagProbe B I F t he hle b ⊔ (listProbe B I τ q a he b rows).pull b
        (times (V (Fin m) (tensorRing E (T Z (l+1)))) P) := by
  intro H
  have hg : Probe.tap b ≤ flagProbe B I F t he hle b := Probe.tap_le_pull _ _ _
  let Q (i : ι) := (jetProbe B I (τ i).1 (τ i).2 (q i) he).raw.shift b
  let f (i : ι) := readRow Z (l+1) d (a i)
  have hr := times_join b P _ hg Q f rows
  refine Eq.trans ?_ hr.symm
  exact pull_list b (expand Z E (l+1) m) _ _ (fun i =>
    (matrixCut H (idealMatrix τ q i) b).pull b
      (actM (chooseRep (ordinary Z (l+1) d)) (testMatrix P a i)))
    (fun i => (Q i).pull b (scaledRead Z (l+1) d P (a i)))
    (pull_flag B I F t he hle hx ht b)
    (read_jet B I τ q P a hx he b) rows

end
end Erdos366.Diagonal
