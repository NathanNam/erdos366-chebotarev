import X19Actions
import X19Jet
import X19Square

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

omit [IsGalois ℚ E] [Fintype ι] in
theorem row_expand (i : ι) :
    ∀ᶠ k in Z.U, ∀ y,
      actM (chooseRep (ordinary Z (l+1) d)) (testMatrix P a i)
        k (expand Z E (l+1) m k y) =
        Diagonal.single Z E (l+1) k (scaledRead Z (l+1) d P (a i) k y) := by
  let D : Matrix (Fin 1) (Fin m) ((prism v.resPrime).R E) :=
    Matrix.of fun _ j => (P : _) * a i j
  have h (w) : singleRow P a i w = D.mulVec w := by
    funext j
    change (P : (prism v.resPrime).R E) * (∑ k, a i k * w k) =
      ∑ k, ((P : (prism v.resPrime).R E) * a i k) * w k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
  filter_upwards [rectangular_action Z (l+1) d D (singleRow P a i) h,
    read_weight Z (l+1) d P (a i)] with k hk hp y
  refine (hk y).trans ?_
  funext j
  exact congrArg (Over.proj j.2) (hp y)

omit [Fintype ι] in
theorem read_jet (hx : x ≠ 0)
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (b : Plane) (i : ι) :
    ((matrixCut (checked_model B I he hx) (idealMatrix τ q i) b).pull b
      (actM (chooseRep (ordinary Z (l+1) d)) (testMatrix P a i))).pull b
      (expand Z E (l+1) m) =
    ((jetProbe B I (τ i).1 (τ i).2 (q i) he).raw.shift b).pull b
      (scaledRead Z (l+1) d P (a i)) := by
  rw [pull_square _ _ _ _ _ _ (row_expand (Z:=Z) (l:=l) (d:=d) P a i),
    generator_jet B I τ q hx he b i]

end
end Erdos366.Diagonal
