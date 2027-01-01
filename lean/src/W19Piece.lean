import W19Fold
import W19Matrices
import W19Difference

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

open Erdos366.Flag
variable {σ : Type} {ω : Ultrafilter σ} {J : Series ω} {I : Sector}
variable {X : σ → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {p : Nat.Primes} {x : Tilt p} {L : ℕ} {w : ℝ}
variable {B : Coeff ω (prism p).A X} {G : BProbe J I X} (H : Drop.Model B G x L w)
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p)

/-- Spectral 8043–8062. Each matrix cut is pulled back on the same
input. Any list visiting every target component suffices, in any order. -/
theorem piece_increment (hL : enough τ q x L)
    (b : Plane) (l : List ι) (hl : ∀ i, i ∈ l) :
    (addRows H (idealMatrix τ q) (testMatrix P a) b (matrixCut H (tapMatrix F u) b) l).cap b -
      (matrixCut H (tapMatrix F u) b).cap b =
      BProbe.scale ω I ((nu p x * ∑ i, (q i : ℝ) - finiteCost τ q P a F u x) * w) := by
  obtain ⟨ψ,hψ,_⟩ := rows_descend τ q P a x L H.ne hL
  obtain ⟨hv,hw,he⟩ := encoded_difference τ q P a F u x L H.ne ψ hψ
  have ht : matrixCut H (tapMatrix F u) b = moved H hv b :=
    moved_congr H _ _ (encoded_taps F u x L).symm b
  have hr := fold_all H (idealMatrix τ q) (testMatrix P a) hv hw b l hl
    (encoded_rows τ q P a x L H.ne hL ψ hψ)
  rw [ht,hr,common_floor,he]

end
end Erdos366.FrameCost
