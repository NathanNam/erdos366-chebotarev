import DilBase
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable [NeZero M]

omit [NeZero M] in
theorem left_component_cont (χ : DirichletCharacter ℂ M) {X : Profile ℕ} (hX : Ready M X) :
    Continuous (componentMellin χ X) := by
  have hf : Continuous (𝓕 (wave χ X)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr (hX.waves χ).1)]
    exact BoundedContinuousFunction.continuous _
  exact (hf.comp (continuous_id.div_const (2*Real.pi))).congr
    (fun t => (mellin_fourier χ X t).symm)

theorem left_mult_meas (χ : DirichletCharacter ℂ M) : Measurable (mult χ) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc : Continuous center := by unfold center; fun_prop
  have hL : Continuous (fun t => LFunction χ.primitiveCharacter (center t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : center t ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      norm_num [center] at this
    exact (differentiableAt_LFunction _ _ (.inl hn)).continuousAt.comp hc.continuousAt
  exact ((Measurable.div ((measurable_deriv (LFunction χ.primitiveCharacter)).comp
    hc.measurable) hL.measurable)).neg

def leftFactor (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop) (t : ℝ) :=
  conj (componentMellin χ (fullPulse d) t) * (mult χ t * componentMellin χ (tableBit s) t)

/-- Full complex integrability in the reverse orientation follows from equality
of norms with the forward orientation, without transferring the phase. -/
theorem left_int (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Integrable (leftFactor χ d s) := by
  have hx := ready_pulse d
  have hy := ready_test s hg
  have ht := (translate (hy.waves χ) (errWave_ready hm hl χ d)
    (mellin_fourier χ (tableBit s)) (err_fourier χ d) 0).1
  have hme : Measurable (leftFactor χ d s) :=
    (left_component_cont χ hx).star.measurable.mul
      ((left_mult_meas χ).mul (left_component_cont χ hy).measurable)
  refine (ht.mul_const ((2*Real.pi:ℝ):ℂ)).mono hme.aestronglyMeasurable ?_
  filter_upwards [err_symbol hm hl χ d] with t h
  have hp : ((2*Real.pi:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [leftFactor,shiftPair,Corr.phase,zero_mul,neg_zero,Complex.ofReal_zero,
    Complex.exp_zero,one_mul,h,div_mul_cancel₀ _ hp,norm_mul,RCLike.norm_conj]
  exact le_of_eq (by ring)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms left_component_cont
#print axioms left_mult_meas
#print axioms leftFactor
#print axioms left_int
