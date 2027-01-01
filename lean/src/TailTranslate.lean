import TailPlancherel
import TailAxis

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
theorem err_translate (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d e : Pulse M) :
    Integrable (timePair χ d e) ∧ Integrable (freqPair χ d e) ∧
      (∫ w, timePair χ d e w) = ∫ ξ, freqPair χ d e ξ := by
  have hw := (ready_pulse e).waves χ
  have h := errWave_ready hm hl χ d
  have hi : Integrable (fun w => conj (wave χ (fullPulse e) w) * errWave χ d w) :=
    hw.2.star.integrable_mul h.2
  have he := translate hw h (mellin_fourier χ (fullPulse e)) (err_fourier χ d) 0
  simp only [sub_zero] at he
  exact ⟨hi.re, he.1.re, (integral_re hi).trans ((congrArg Complex.re he.2).trans
    (integral_re he.1).symm)⟩

def mult (χ : DirichletCharacter ℂ M) (ξ : ℝ) :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  (-(logDeriv (LFunction χ.primitiveCharacter) (center ξ)))

theorem freq_cancel (χ : DirichletCharacter ℂ M) (d e : Pulse M) (ξ : ℝ)
    (hd : errMellin χ d ξ =
      mult χ ξ * componentMellin χ (fullPulse d) ξ)
    (he : errMellin χ e ξ =
      mult χ ξ * componentMellin χ (fullPulse e) ξ) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    (freqPair χ d e ξ + freqPair χ e d ξ) / 2 =
      -(primeSymbol χ.primitiveCharacter ξ * componentWeight χ (fullPulse d) (fullPulse e) ξ) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  simp only [freqPair,shiftPair,phase,zero_mul,neg_zero,Complex.ofReal_zero,Complex.exp_zero,
    one_mul,hd,he,mult,primeSymbol,componentWeight,Complex.div_ofReal_re,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms err_translate
#print axioms mult
#print axioms freq_cancel
