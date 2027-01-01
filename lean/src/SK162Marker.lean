import OAI.NumberTheory.Beal.SpectralBound.Markers
import SK161End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Window at the old frequency r. I and J are nominal bands, c is
the leaf share and κ is the current scale. -/
def markerProfile (c κ : ℝ) (I J : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if r/c ∈ J ∧ r/(c*κ*p.val) ∈ I then κ * Real.log p.val / r else 0

/-- Common marker top for the reduced test. -/
def markerTop (p : Nat.Primes) : ℝ := reciprocalCap d * Real.log p.val / p.val

def markerAmount (c κ : ℝ) (I J : Band) (p : Nat.Primes) : ℝ :=
  ∫ r, markerProfile c κ I J p r ∂logHaar

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerProfile
#print axioms Erdos366.Skeleton.Neutral.markerTop
#print axioms Erdos366.Skeleton.Neutral.markerAmount
