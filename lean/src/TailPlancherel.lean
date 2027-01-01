import TailAxisBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem err_factor (χ : DirichletCharacter ℂ M) (d : Pulse M) (w : ℝ) :
    errWave χ d w = (Real.exp (-w/2) : ℂ) *
      coeff χ (fun b => remainder d b (Real.exp w)) := by
  rw [errWave,coeff,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [errAxis,Complex.ofReal_mul,mul_left_comm]

def errMellin (χ : DirichletCharacter ℂ M) (d : Pulse M) (ξ : ℝ) : ℂ :=
  ∫ v in Set.Ioi (0:ℝ), coeff χ (fun b => remainder d b v) * (v:ℂ) ^ (-center ξ) / v

omit [NeZero M] in
theorem err_fourier (χ : DirichletCharacter ℂ M) (d : Pulse M) (ξ : ℝ) :
    errMellin χ d ξ = 𝓕 (errWave χ d) (ξ/(2*Real.pi)) := by
  rw [errMellin,← integral_comp_exp,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with w
  rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero w)),
    exp_center_cpow, Circle.smul_def, smul_eq_mul,err_factor]
  ring

def timePair (χ : DirichletCharacter ℂ M) (d e : Pulse M) (w : ℝ) : ℝ :=
  (conj (wave χ (fullPulse e) w) * errWave χ d w).re

def freqPair (χ : DirichletCharacter ℂ M) (d e : Pulse M) (ξ : ℝ) : ℝ :=
  (shiftPair (componentMellin χ (fullPulse e)) (errMellin χ d) 0 ξ).re

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms err_factor
#print axioms errMellin
#print axioms err_fourier
#print axioms timePair
#print axioms freqPair
