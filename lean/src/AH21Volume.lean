import AH21Scale
import AH21Point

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
open Erdos366.Bands
variable [Fintype γ] (color : ℝ → γ)

def changedVolume :=
  ∑ j : Cell A false γ, ∫ u in piece color j, revised g q j π C Z F w u / u^2

omit [NumberField E] [IsGalois ℚ E] in
def determinantCost :=
  ∑ j : Cell A false γ, sourceCost (location g q j) (countAt q j)
    (outer q pos D j) (C j) (piece color j)

/-- On the actual graph rows of the overlap, with the same basis and
weights, undo the determinant gain on the original frequencies. -/
theorem volume_change (hc : ∀ y, MeasurableSet {u | color u = y})
    (hf : Free A g (graphRows π pos D)) (h : Valid g q pos D C)
    (a : Paired g q pos D C Z) :
    (∫ u in Cells.base p, Transport.cost (data A g q (graphRows π pos D) hf) F w u / u^2) =
      changedVolume g q π C Z F w color - determinantCost g q pos D C color := by
  rw [volume_integral A color g q _ F w hf hc,changedVolume,determinantCost,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := band_integrable (band_piece hc j) _ (continuous_revised g q pos D j π C Z F w h a)
  let v := correction (location g q j) (countAt q j) (outer q pos D j) (C j)
  have hv := band_integrable (band_piece hc j) (fun _ => v) continuous_const
  rw [← correction_source _ _ _ _ (band_piece hc j),← integral_sub hi hv]
  exact setIntegral_congr_fun (band_piece hc j).measurable fun u _ => by
    rw [change_point g q pos D j π C Z F w hf h a,sub_div]

end
end Erdos366.GraphLift
