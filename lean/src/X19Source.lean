import X19Assembly
import X19Cap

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

/-- Spectral 8030–8062. In a fixed frame the tap probe is the pull of
lower masters by the flag. The other term is the join of actual
aligned jet readings, pulled by the single multiplier on the input. -/
theorem diagonal_increment (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0)
    (hL : enough τ q x (l+1)) (b : Plane) (rows : List ι) (hr : ∀ i, i ∈ rows) :
    let G := flagProbe B I F t he hle b
    let J := listProbe B I τ q a he b rows
    (G ⊔ J.pull b (times (V (Fin m) (tensorRing E (T Z (l+1)))) P)).cap b - G.cap b =
      BProbe.scale Z.U I ((nu v.resPrime x * ∑ i, (q i : ℝ) -
        finiteCost τ q P a F t x) * width s) := by
  let H := checked_model B I he hx
  let G₀ := matrixCut H (tapMatrix F t) b
  have hs := Eventually.of_forall (f := Z.U.toFilter) (expand_onto Z E (l+1) m)
  have hg := cut_floor H (tapMatrix F t) b
  have hj := rows_floor H (idealMatrix τ q) (testMatrix P a) b G₀ hg rows
  have h := frame_increment B I τ q P a F t x hx he hL b rows hr
  dsimp only at h ⊢
  rw [← join_on_input B I τ q P a F t he hle hx ht b rows,
    ← pull_flag B I F t he hle hx ht b,
    Probe.cap_pull_of_surjective _ _ hj hs,Probe.cap_pull_of_surjective _ _ hg hs]
  exact h

end
end Erdos366.Diagonal
