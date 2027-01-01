import PlanEnd
import PulseMeshPsi
import PulseMeshKernel
import BandConstantBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}
def segment (M j B A : ℕ) := (Ioc B A).filter (fun n => n % M = j)

def tally (M j B A : ℕ) : ℝ := ((segment M j B A).card : ℝ)

def logSegment (M j B A : ℕ) : ℝ := ∑ n ∈ segment M j B A, Real.log n

def topN (d : Pulse M) (v : ℝ) := ⌊v/d.l⌋₊
def botN (d : Pulse M) (v : ℝ) := ⌊v/d.r⌋₊
def baseN (d : Pulse M) (v : ℝ) := ⌊(largeSlope d - smallSlope d)*v⌋₊
def residue (d : Pulse M) (b : ℕ) := d.a*b%M

def back (M q b : ℕ) := (((q : ZMod M)⁻¹ * (b : ZMod M)) : ZMod M).val

def column (M q b : ℕ) (x : ℕ → ℝ) : ℝ :=
  if M ∣ q then avg M x else x (back M q b)

def meshSum (M : ℕ) (D : Mesh) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ contributing M D, Real.log p.val * ∑ r ∈ range D.M, f (p.val^(r+1))

def response (M : ℕ) (D : Mesh) (X : Profile ℕ) (b : ℕ) (v : ℝ) :=
  meshSum M D fun q => column M q b (tableSample X (v/q))

def oriented (M : ℕ) (D : Mesh) (X Y : Profile ℕ) (v : ℝ) :=
  avg M fun b => (Y b v : ℝ) * response M D X b v

def diagonal (M : ℕ) (X Y : Profile ℕ) (v : ℝ) :=
  Real.log M * (avg M (fun b => (X b v:ℝ) * (Y b v:ℝ)) -
    avg M (tableSample X v) * avg M (tableSample Y v))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms segment
#print axioms tally
#print axioms logSegment
#print axioms topN
#print axioms botN
#print axioms baseN
#print axioms residue
#print axioms back
#print axioms column
#print axioms meshSum
#print axioms response
#print axioms oriented
#print axioms diagonal
