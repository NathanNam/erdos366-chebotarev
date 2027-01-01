import TailPlancherel
import TailRegularBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

theorem neg_mellin (f : ℝ → ℂ) (s : ℂ) :
    (∫ v in Set.Ioi (0:ℝ), f v * (v:ℂ) ^ (-s) / v) = mellin f (-s) := by
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have h := Complex.ofReal_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp hv))
  dsimp only
  rw [Complex.cpow_sub (-s) 1 h,Complex.cpow_one,smul_eq_mul]
  ring

omit [NeZero M] in
theorem pulse_mellin (χ : DirichletCharacter ℂ M) (d : Pulse M) (t : ℝ) :
    componentMellin χ (fullPulse d) t =
    mellin (fun v => coeff χ (tableSample (fullPulse d) v)) (-(center t)) := by
  rw [← neg_mellin]
  simp only [componentMellin,coeff,tableSample,Complex.ofReal_natCast]

def responseCoeff (χ : DirichletCharacter ℂ M) (d : Pulse M) (v : ℝ) :=
  coeff χ (fun b => H d b v)

def slopeCoeff (χ : DirichletCharacter ℂ M) (d : Pulse M) :=
  coeff χ (fun _ => leading d)

omit [NeZero M] in
theorem err_coeff (χ : DirichletCharacter ℂ M) (d : Pulse M) (v : ℝ) :
    coeff χ (fun b => remainder d b v) =
    responseCoeff χ d v - slopeCoeff χ d * (v:ℂ) := by
  simp only [remainder,responseCoeff,slopeCoeff,coeff,Complex.ofReal_sub,Complex.ofReal_mul,
    mul_sub,sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  ring

omit [NeZero M] in
theorem err_mellin (χ : DirichletCharacter ℂ M) (d : Pulse M) (t : ℝ) :
    errMellin χ d t =
    mellin (fun v : ℝ => responseCoeff χ d v - slopeCoeff χ d * (v:ℂ)) (-(center t)) := by
  rw [errMellin,← neg_mellin]
  simp_rw [err_coeff]

omit [NeZero M] in
theorem resp_zero (hl : 2 < M) (χ : DirichletCharacter ℂ M) (d : Pulse M)
    (v : ℝ) (hv : 0 < v) (hv1 : v < 1) : responseCoeff χ d v = 0 := by
  simp [responseCoeff,coeff,fun b => response_below hl d b hv hv1]

theorem neg_diff {f : ℝ → ℂ} {s : ℂ} (hd : DifferentiableAt ℂ (mellin f) (-s)) :
    DifferentiableAt ℂ (fun z => mellin f (-z)) s :=
  hd.comp s (differentiableAt_id.neg)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms neg_mellin
#print axioms pulse_mellin
#print axioms responseCoeff
#print axioms slopeCoeff
#print axioms err_coeff
#print axioms err_mellin
#print axioms resp_zero
#print axioms neg_diff
