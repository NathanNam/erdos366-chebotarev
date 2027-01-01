import AH21Axis
import AH21ZeroCost

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer Erdos366.BlockFlag Erdos366.Cells Erdos366.Primary
open Global366 OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k r : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ)
variable (π : Layout m k r) (C : Table A q γ E k) (Z : Table A q γ E m)
variable [Fintype β] [NumberField E] [IsGalois ℚ E]
  (F : Coordinates p E r) (w : Fin r → ℝ)

def revised (u : ℝ) :=
  signedCost (location g q i) (countAt q i) F (together π (Z i) (C i)) (fun j => u*w j)

theorem change_point (hf : Free A g (graphRows π pos D)) (h : Valid g q pos D C)
    (a : Paired g q pos D C Z) (u : ℝ) :
    signedCost (slot A false g i) (entries A false q i) F
      (fun z j => (entries A false (graphRows π pos D) i z j : E)) (fun j => u*w j) =
      revised g q i π C Z F w u -
        correction (location g q i) (countAt q i) (outer q pos D i) (C i) := by
  rw [signed_positive _ _ F _ (independent_cells A g (graphRows π pos D) hf i)]
  change signedCost (location g q i) (countAt q i) F
    (fun z : Live q i => fun j => (entries A false (graphRows π pos D) i z.val j : E))
    (fun j => u*w j) = _
  rw [live_rows]
  exact joint_change π (location g q i) (countAt q i) (earlier q pos i E)
    (outer q pos D i) (C i) (Z i) (h i) (a i) F (fun j => u*w j)

theorem continuous_revised (h : Valid g q pos D C) (a : Paired g q pos D C Z) :
    Continuous (revised g q i π C Z F w) := by
  have hg := graph_filtered π (location g q i) (countAt q i) (earlier q pos i E)
    (outer q pos D i) (C i) (Z i) (h i) (a i)
  exact (signed_laws _ _ F _ (right_free _ _ _ _ hg)).2.2.2.1.comp
      (show Continuous (fun u : ℝ => (fun j => u*w j)) from by fun_prop)

end
end Erdos366.GraphLift
