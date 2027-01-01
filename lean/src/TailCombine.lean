import TailIntegrate
import TailTranslate

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

theorem frequency_total (hm : M.Prime) (hl : 2 < M) (d e : Pulse M) :
    twoArithmetic d e = -∑ χ : DirichletCharacter ℂ M,
      ∫ ξ, (freqPair χ d e ξ + freqPair χ e d ξ) / 2 := by
  rw [time_kernel hm,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro χ _
    have hd := err_translate hm hl χ d e
    have he := err_translate hm hl χ e d
    rw [integral_div,integral_div,integral_add hd.1 he.1,integral_add hd.2.1 he.2.1,hd.2.2,he.2.2]
  · intro χ _
    exact ((err_translate hm hl χ d e).1.add (err_translate hm hl χ e d).1).div_const _

theorem frequency_value (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    (hd : ∀ χ : DirichletCharacter ℂ M, ∀ᵐ ξ : ℝ, errMellin χ d ξ =
      mult χ ξ * componentMellin χ (fullPulse d) ξ)
    (he : ∀ χ : DirichletCharacter ℂ M, ∀ᵐ ξ : ℝ, errMellin χ e ξ =
      mult χ ξ * componentMellin χ (fullPulse e) ξ) :
    twoArithmetic d e = twoTarget d e := by
  rw [frequency_total hm hl,twoTarget,← sum_neg_distrib]
  apply sum_congr rfl
  intro χ _
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [primeValue, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hd χ, he χ] with ξ h k
  exact neg_eq_iff_eq_neg.mpr (freq_cancel χ d e ξ h k)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms frequency_total
#print axioms frequency_value
