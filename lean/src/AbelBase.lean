import DilEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def logError (M j : ℕ) (t : ℝ) :=
  logSegment M j 0 ⌊t⌋₊ - (t*Real.log t-t)/M

def sawError (u a t : ℝ) :=
  -saw (u*t+a) * Real.log t + ∫ v in (1:ℝ)..t, v⁻¹ * saw (u*v+a)

structure LogMean (f : ℝ → ℝ) (K : ℝ) : Prop where
  int : ∀ x : ℝ, 1 ≤ x → IntervalIntegrable f volume 1 x
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |∫ t in (1:ℝ)..x, f t - K| ≤ C * (1+Real.log x)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms logError
#print axioms sawError
#print axioms LogMean
