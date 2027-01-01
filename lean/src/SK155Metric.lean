import SK154End
import FitMain
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Dual form on the free y columns after the difference rows vanish. -/
def rawQ (b : Stage d) (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) : ℝ :=
  (∑ i : Padded d, Real.exp (-2 * scaledMass d i) *
    ‖∑ j, τ (b.rows i j : E) * w j‖^2) + ∑ j, ‖w j‖^2

def stageGS (b : Stage d) (h : Option S) (r : Coord n S → ℂ)
    (prev : (Coord n S → ℂ) → Prop) : ℝ :=
  (∑ τ : E →ₐ[ℚ] ℂ, Real.log (peak (rawQ d b τ) (restrictTo d h prev) r)) /
    (Module.finrank ℚ E : ℝ)

end
end Erdos366.Skeleton.Neutral
