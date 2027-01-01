import PlanBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def charAvg {M : ℕ} (χ : DirichletCharacter ℂ M) (p : ℕ → ℕ → ℝ) : ℝ :=
  (∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M, (conj (χ (a : ZMod M)) * χ (b : ZMod M)).re * p a b) /
    ((M:ℝ)-1)^2

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms charAvg
