import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def stepTerm {M : ℕ} (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (n : ℕ) (v : ℝ) : ℂ :=
  twist χ n * (gridCoeff χ s (v/n) * (pulseShift χ d v / (v:ℂ)^2))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms stepTerm
