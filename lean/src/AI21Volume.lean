import AI21Point
import AI21Mass

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open MeasureTheory Set
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ) (C : Table A q γ E k) (Y : Table A q γ E m)
variable [Fintype β] [NumberField E] [IsGalois ℚ E]
  (F : Coordinates p E k) (w : Fin k → ℝ)
variable [Fintype γ] (color : ℝ → γ)

def outerVolume :=
  ∑ i : Cell A false γ, ∫ u in piece color i, leading g q i C F w u / u^2

omit [Fintype γ] in
theorem cell_split (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : Valid g q pos D C) (U t : ℝ) (hw : ∀ j, t+w j ≤ U)
    (hg : ∀ j, cellPrice g q pos D i C Y F h ≤ U - (t+w j)) :
    (∫ u in piece color i, revised g q i (layout m k) C Y (onGraph m F)
      (weights (layout m k) U (fun j => t+w j)) u / u^2) =
    t * (orderSum (countAt q i) * ∫ u in piece color i, (1:ℝ) / u) +
      ∫ u in piece color i, leading g q i C F w u / u^2 := by
  have hs := band_piece hc i
  have hl := ((linear_band hs).const_mul (orderSum (countAt q i))).const_mul t
  have hd := band_integrable hs _ (continuous_leading g q pos D i C F w h)
  rw [← integral_const_mul,← integral_const_mul,← integral_add hl hd]
  refine setIntegral_congr_fun hs.measurable fun u hu => ?_
  rw [split_point g q pos D i C Y F w h U t u hu.1.1.1 hw hg]
  have hn := (hs.pos hu).ne'
  field_simp
  ring

/-- The volume of the changed graph reduces to the shifted outer block.
The coefficient of the shift is measured before alignment. -/
theorem volume_split (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : Valid g q pos D C) (U t : ℝ) (hw : ∀ j, t+w j ≤ U)
    (hg : ∀ i j, cellPrice g q pos D i C Y F h ≤ U - (t+w j)) :
    changedVolume g q (layout m k) C Y (onGraph m F)
      (weights (layout m k) U (fun j => t+w j)) color =
    t * originalMass A q + outerVolume g q C F w color := by
  rw [changedVolume,outerVolume,active_mass q color hc,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => cell_split g q pos D a C Y F w color hc h U t hw (hg a)

end
end Erdos366.HeadBlock
