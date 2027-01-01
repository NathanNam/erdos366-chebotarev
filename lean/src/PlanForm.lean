import PlanOrthBase
import PlanKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}
def massAt (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) :=
  charAvg χ (fun a b => physical X Y a b 1)
def regAt (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) :=
  charAvg χ (fun a b => regular (physical X Y a b))
def refAt (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) :=
  charAvg χ (fun a b => reflected (physical X Y a b))

def charForm (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) : ℝ :=
  ((Real.log χ.conductor - (Real.eulerMascheroniConstant + Real.log (2*Real.pi))) *
    massAt χ X Y + (regAt χ X Y + regAt χ Y X)/2 -
    (χ (-1)).re * ((refAt χ X Y + refAt χ Y X)/2)) / 2

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms massAt
#print axioms regAt
#print axioms refAt
#print axioms charForm
