import AA19Forward
import X19ModRead

namespace Erdos366.Cells
noncomputable section
open Erdos366.Diagonal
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
    (P : ℕ) (a : ι → Fin m → 𝓞 E) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : Fin m → Tilt v.resPrime)

variable (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)

local notation "N" => v.resPrime.val ^ (l+1)

omit [IsGalois ℚ E] in
theorem mod_flag_eq_mod
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (b : Plane) :
    (flagProbe B I F t he hle b).pull b (literalVec Z E (l+1) m) =
      modFlag B I M t he hle b :=
  pull_square b _ _ _ _ (fun _ => flagO E (v.resPrime.val ^ (l+1)) M) (literal_forward_mod Z (l+1) d F M hM)

end
end Erdos366.Cells
