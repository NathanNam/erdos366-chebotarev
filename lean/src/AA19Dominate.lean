import AA19Literal
import Y19Dominate

namespace Erdos366.Cells
noncomputable section
open Erdos366.Bands
set_option autoImplicit false
set_option maxHeartbeats 800000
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
open Erdos366.Diagonal Erdos366.Sep
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s t : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (C : Frame Z (l+1) d t) (I : Sector)
    (E : Type) [Field E] [NumberField E] (m : ℕ)

variable [IsGalois ℚ E] {ι : Type} {x : Tilt v.resPrime}
    (τ : ι → Layer.Slot v.resPrime E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → 𝓞 E) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : Fin m → Tilt v.resPrime)
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)

theorem mod_below_mod
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0) (b : Plane) (rows : List ι) :
    let G := modFlag B I M t he hle b
    let J := modList B I τ q a he b rows
    G ⊔ J.pull b (times (fun _ => Fin m → ModO E (v.resPrime.val^(l+1))) P) ≤
      (roof B I E m).raw.shift b := by
  have h₁ := joined_below B I τ q P (rowsOver v.resPrime a) F t he hle hx ht b rows
  have h₂ := multi_mono E (block_mono B I (ceiling_admissible v.resPrime (l+1) d) he he.2)
  have h₃ : copies (Fin m) (multi Z E (block B I he)) ≤
       copies (Fin m) (multi Z E (block B I (ceiling_admissible v.resPrime (l+1) d))) :=
    product_mono (P := fun _ : Fin m => multi Z E (block B I he))
      (Q := fun _ => multi Z E (block B I (ceiling_admissible v.resPrime (l+1) d))) (fun _ => h₂)
  dsimp only at h₁ ⊢
  rw [← restrict_join_mod B I τ q P a M F t he hle hM b rows,Bands.roof,BProbe.raw_pull,
    ← pull_shift_zero]
  exact Probe.pull_mono _ (h₁.trans (Probe.shift_le_shift_iff.mpr (BProbe.raw_mono h₃)))

end
end Erdos366.Cells
