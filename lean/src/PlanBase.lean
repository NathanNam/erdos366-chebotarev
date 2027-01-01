import CorrEnd
import CorrAxisL1
import Mathlib.Analysis.Fourier.FourierTransform

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def axisC (X : Profile ℕ) (a : ℕ) (w : ℝ) : ℂ := (axis X a w : ℂ)

def wave {M : ℕ} (χ : DirichletCharacter ℂ M) (X : Profile ℕ) (w : ℝ) : ℂ :=
  (∑ a ∈ Ico 1 M, χ (a : ZMod M) * axisC X a w) / ((M:ℂ)-1)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms axisC
#print axioms wave
