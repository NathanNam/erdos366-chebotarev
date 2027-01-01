import AbelBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate

structure MeansTo (f : ℝ → ℂ) (K : ℂ) : Prop where
  int : ∀ x : ℝ, 1 ≤ x → IntervalIntegrable (fun t => f t - K) volume 1 x
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    ‖∫ t in (1:ℝ)..x, f t - K‖ ≤ C * (1+Real.log x)

def fluct (f : ℝ → ℂ) (K : ℂ) := clipped (fun x => conj (f x - K))
def regPart (f : ℝ → ℂ) (K : ℂ) (z : ℂ) :=
  (2-z)*mellin (prim (fluct f K)) (z-2)

def errFunction {M : ℕ} (χ : DirichletCharacter ℂ M) (d : Pulse M) (v : ℝ) :=
  coeff χ (fun b => remainder d b v)
def pulFunction {M : ℕ} (χ : DirichletCharacter ℂ M) (d : Pulse M) (v : ℝ) :=
  coeff χ (tableSample (fullPulse d) v)
def pulMean {M : ℕ} (χ : DirichletCharacter ℂ M) := coeff χ (fun _ => 1/2)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms MeansTo
#print axioms fluct
#print axioms regPart
#print axioms errFunction
#print axioms pulFunction
#print axioms pulMean
