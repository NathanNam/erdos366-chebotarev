import TailEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

/-- Left and right arguments are distinguished before the real part is taken. -/
def orientedFreq (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (ξ : ℝ) : ℝ :=
  (conj (componentMellin χ Y ξ) * (mult χ ξ * componentMellin χ X ξ)).re / (2*Real.pi)

def orientedValue (M : ℕ) [NeZero M] (X Y : Profile ℕ) :=
  ∑ χ : DirichletCharacter ℂ M, ∫ ξ, orientedFreq χ X Y ξ

theorem freq_sum (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (ξ : ℝ) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    orientedFreq χ X Y ξ + orientedFreq χ Y X ξ =
      -2 * (primeSymbol χ.primitiveCharacter ξ * componentWeight χ X Y ξ) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  simp only [orientedFreq,mult,primeSymbol,componentWeight,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  ring

def mixedTime (χ : DirichletCharacter ℂ M) (d : Pulse M) (Y : Profile ℕ) (w : ℝ) :=
  (conj (wave χ Y w) * errWave χ d w).re

theorem mixed_transfer (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) {Y : Profile ℕ} (hy : Ready M Y) :
    Integrable (mixedTime χ d Y) ∧ Integrable (orientedFreq χ (fullPulse d) Y) ∧
      (∫ w, mixedTime χ d Y w) = ∫ ξ, orientedFreq χ (fullPulse d) Y ξ := by
  have hw := hy.waves χ
  have h := errWave_ready hm hl χ d
  have hi : Integrable (fun w => conj (wave χ Y w) * errWave χ d w) :=
    hw.2.star.integrable_mul h.2
  have he := translate hw h (mellin_fourier χ Y) (err_fourier χ d) 0
  simp only [sub_zero] at he
  have ha : (fun ξ => (shiftPair (componentMellin χ Y) (errMellin χ d) 0 ξ).re)
      =ᵐ[volume] orientedFreq χ (fullPulse d) Y := by
    filter_upwards [err_symbol hm hl χ d] with ξ hξ
    simp only [orientedFreq,shiftPair,phase,zero_mul,neg_zero,Complex.ofReal_zero,
      Complex.exp_zero,one_mul,Complex.div_ofReal_re,hξ]
  refine ⟨hi.re,he.1.re.congr ha,?_⟩
  exact (integral_re hi).trans ((congrArg Complex.re he.2).trans
    ((integral_re he.1).symm.trans (integral_congr_ae ha)))

theorem mixed_reverse (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Integrable (orientedFreq χ (tableBit s) (fullPulse d)) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hx := ready_pulse d
  have hy := ready_test s hg
  have hi := contact_integrable hx hy (controlled_pulse hl d) (controlled_test s hg)
    (common_fixed hl d s hg) χ
  apply ((hi.const_mul (-2:ℝ)).sub (mixed_transfer hm hl χ d hy).2.1).congr
  filter_upwards with ξ
  simp only [Pi.sub_apply]
  exact sub_eq_of_eq_add' (freq_sum χ (fullPulse d) (tableBit s) ξ).symm

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms orientedFreq
#print axioms orientedValue
#print axioms freq_sum
#print axioms mixedTime
#print axioms mixed_transfer
#print axioms mixed_reverse
