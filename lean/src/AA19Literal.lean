import AA19ModFlag
import X19LiteralEnd

namespace Erdos366.Cells
noncomputable section
open Erdos366.Diagonal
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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {s : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector) {x : Tilt v.resPrime}

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot v.resPrime E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → 𝓞 E) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : Fin m → Tilt v.resPrime)

variable (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)


omit [Fintype ι] in
/-- The scaled join restricts to the scaled join on the literal quotient.
The multiplication by P is applied once, on the common input. -/
theorem restrict_join_mod
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (b : Plane) (rows : List ι) :
    let G := flagProbe B I F t he hle b
    let J := listProbe B I τ q (rowsOver v.resPrime a) he b rows
    (G ⊔ J.pull b (times (V (Fin m) (tensorRing E (T Z (l+1)))) P)).pull b
        (literalVec Z E (l+1) m) =
      modFlag B I M t he hle b ⊔ (modList B I τ q a he b rows).pull b
        (times (fun _ => Fin m → ModO E (v.resPrime.val^(l+1))) P) := by
  dsimp only
  rw [Probe.pull_sup,commute,mod_flag_eq_mod B I M F t he hle hM b,mod_list_eq]

/-- Spectral 8016–8062 on one band piece with constant energies.
The two capacities now use the literal quotient. There is no
independence, distinctness or positive-order requirement. -/
theorem literal_increment_mod
    (hi : Inside v.resPrime.val s)
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0)
    (hL : enough τ q x (l+1)) (b : Plane) (rows : List ι) (hr : ∀ i, i ∈ rows) :
    let G := modFlag B I M t he hle b
    let J := modList B I τ q a he b rows
    (G ⊔ J.pull b (times (fun _ => Fin m → ModO E (v.resPrime.val^(l+1))) P)).cap b - G.cap b =
      BProbe.scale Z.U I ((nu v.resPrime x * ∑ i, (q i : ℝ) -
        finiteCost τ q P (rowsOver v.resPrime a) F t x) * width s) := by
  have h := diagonal_increment B I τ q P (rowsOver v.resPrime a) F t he hle hx ht hL b rows hr
  have hu := joined_below B I τ q P (rowsOver v.resPrime a) F t he hle hx ht b rows
  have hg : Probe.tap b ≤ flagProbe B I F t he hle b := Probe.tap_le_pull _ _ _
  have h₁ := literal_cap B I E he hi b _ (le_sup_of_le_left hg) hu
  have h₂ := literal_cap B I E he hi b _ hg (le_sup_left.trans hu)
  dsimp only
  rw [← restrict_join_mod B I τ q P a M F t he hle hM b rows,
    ← mod_flag_eq_mod B I M F t he hle hM b,h₁,h₂]
  exact h

end
end Erdos366.Cells
