import BandArchSquare

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

def ramp (a b u : ℝ) := max 0 (u*b-a)

def reg (p : ℝ → ℝ) (u : ℝ) := (u * p 1 - p u)/(u*(1-u))
def refK (p : ℝ → ℝ) (u : ℝ) := p u/(u*(1+u))

def J (a b : ℝ) := if a < b then F b - F a - F (b-a) else 0
def Jplus (a b : ℝ) := if a < b then F a + F b - F (a+b) + (a+b)*Real.log 2 else 0

def ov (a b c d u : ℝ) := max 0 (min b (u*d) - max a (u*c))
def corr (D : Mesh) (x y : ℕ → ℝ) (u : ℝ) :=
  gridSum (fun a b => -(ramp a b u)) D x y

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms ramp
#print axioms reg
#print axioms refK
#print axioms J
#print axioms Jplus
#print axioms ov
#print axioms corr
