import PlanBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Translation factor in angular frequency coordinates. -/
def factorAt (t ξ : ℝ) := Real.exp (-t/2) * Real.cos (t*ξ)

def directAt (t ξ : ℝ) := (Real.exp (-t) - factorAt t ξ)/(1-Real.exp (-t))

def reflectedAt (t ξ : ℝ) := factorAt t ξ/(1+Real.exp (-t))

def symbolAt (κ t ξ : ℝ) := directAt t ξ - κ * reflectedAt t ξ

def directMean (w : ℝ → ℝ) (t : ℝ) := ∫ ξ, directAt t ξ * w ξ
def reflectedMean (w : ℝ → ℝ) (t : ℝ) := ∫ ξ, reflectedAt t ξ * w ξ

def summableKernel (w : ℝ → ℝ) : Prop :=
  Integrable (fun z : ℝ × ℝ => directAt z.1 z.2 * w z.2)
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms factorAt
#print axioms directAt
#print axioms reflectedAt
#print axioms symbolAt
#print axioms directMean
#print axioms reflectedMean
#print axioms summableKernel
