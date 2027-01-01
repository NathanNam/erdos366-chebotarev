import SK1893End
import SK1878End
import SK162End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.Prime

theorem remainingSplit1894 (primes : SplitIntervals1876) : remaining1492 := by
  exact calibrationPlan1496 (framed1804Split primes)

theorem remainingSpectral1894 (hd : Spectral96) : remaining1492 := by
  exact remainingSplit1894 (windows1878 hd)

theorem upward2Spectral1894 :
    Spectral96 → Erdos366Paper.HypothesisB → Erdos366Paper.NoSolution := by
  intro hd scan
  exact upward3Frame1492 (remainingSpectral1894 hd) (oldStages_of_density hd) scan

#print remainingSplit1894
#print remainingSpectral1894
#print upward2Spectral1894
#print Erdos366.Skeleton.Prime.Spectral96
#print Erdos366Paper.HypothesisB
#print Erdos366Paper.NoSolution

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remainingSplit1894
#print axioms Erdos366.Skeleton.Neutral.remainingSpectral1894
#print axioms Erdos366.Skeleton.Neutral.upward2Spectral1894
