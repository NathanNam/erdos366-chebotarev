import TailRate

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

def errAxis (d : Pulse M) (b : ℕ) (w : ℝ) : ℝ :=
  Real.exp (-w/2) * remainder d b (Real.exp w)

def errWave (χ : DirichletCharacter ℂ M) (d : Pulse M) (w : ℝ) : ℂ :=
  (∑ b ∈ Ico 1 M, χ (b : ZMod M) * (errAxis d b w : ℂ)) / ((M:ℂ)-1)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms errAxis
#print axioms errWave
