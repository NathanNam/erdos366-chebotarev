import TailPrime

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate Interval
open DirichletCharacter
variable {M : ℕ}

def pulseShift (χ : DirichletCharacter ℂ M) (d : Pulse M) (v : ℝ) : ℂ :=
  conj (coeff χ (fun b => tableSample (fullPulse d) v b - 1/2))

def gridCoeff (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop) (v : ℝ) : ℂ :=
  coeff χ (tableSample (tableBit s) v)

def prim (p : ℝ → ℂ) (x : ℝ) := ∫ v in (0:ℝ)..x, p v

structure GoodShift (p : ℝ → ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable p volume a b
  bound : ∀ x : ℝ, 0 ≤ x → ‖prim p x‖ ≤ C * min x 1

def cellTail (p : ℝ → ℂ) (x : ℝ) :=
  ∫ v in Set.Ioi x, p v / (v:ℂ)^2

def dilation (p g : ℝ → ℂ) (x : ℝ) :=
  ∫ v in Set.Ioi (0:ℝ), g (v/x) * (p v / (v:ℂ)^2)

def dilSeries (a : ℕ → ℂ) (J : ℝ → ℂ) (x : ℝ) := ∑' n : ℕ, a n * J (n*x)

def twist (χ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  (Λ n:ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)

def gridJ (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  dilation (pulseShift χ d) (gridCoeff χ s)

def gridB (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  dilSeries (twist χ) (gridJ χ d s)

def reflected (p : ℝ → ℂ) (z : ℂ) := (2-z) * mellin (prim p) (z-2)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pulseShift
#print axioms gridCoeff
#print axioms prim
#print axioms GoodShift
#print axioms cellTail
#print axioms dilation
#print axioms dilSeries
#print axioms twist
#print axioms gridJ
#print axioms gridB
#print axioms reflected
