import AF21Uniform
import AA19Stable

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open MeasureTheory OAI.NumberTheory.Beal.Profile
open Erdos366.Diagonal Erdos366.Primary Erdos366.Flag Erdos366.Bands
open Erdos366.Cells Erdos366.Depth
open scoped Classical
variable {β : Type} [Fintype β] (A : Family p β) (g : β → Fontaine.Branch p E)
  (q : β → ℕ) (pos : β → Fin m)

def monochrome (_ : ℝ) : Unit := ()

theorem measurable_mono (y : Unit) : MeasurableSet {u | monochrome u = y} := by
  cases y
  simp [monochrome]

omit [IsGalois ℚ E] [NumberField E] in
theorem cells_distinct (hf : Free A g (unitRows E pos)) (i : Cell A false Unit) :
    Distinct (entries A false pos i) (Cells.slot A false g i) := by
  exact distinct_of_independent _ _ (V := fun k j => ((Pi.single k 1 : Fin m → 𝓞 E) j : E))
    (independent_cells A g (unitRows E pos) hf i)

def scalar_sum : ℝ :=
  ∑ i : Cell A false Unit, ∫ u in piece monochrome i,
    total (entries A false pos i) (Cells.slot A false g i) (entries A false q i) / u^2

/-- The unshifted correction assembled over the actual finite alignment. -/
theorem zero_integral (hf : Free A g (unitRows E pos))
    (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E) (hx : Function.Injective X)
    (ha : ∀ i, Outer X (D i)) (F : Coordinates p E r) (hb : Free A g (graph pos X D)) :
    (∫ u in base p, Transport.cost (data A g q (graph pos X D) hb) F (fun _ => 0) u / u^2) =
      scalar_sum A g q pos := by
  rw [volume_integral A monochrome g q (graph pos X D) F _ hb measurable_mono]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (band_piece measurable_mono i).measurable (fun u _ => ?_)
  simp only [mul_zero]
  exact congrArg (· / u^2) (zero_graph _ _ (entries A false q i)
    (cells_distinct A g pos hf i) X D F hx ha)

end
end Erdos366.Fibres
