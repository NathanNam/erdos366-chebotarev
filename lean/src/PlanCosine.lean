import PlanWeight
import PlanFubBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {X Y : Profile ℕ}

theorem phase_symm (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (t ξ : ℝ) :
    ((shiftPair (componentMellin χ X) (componentMellin χ Y) t ξ).re +
      (shiftPair (componentMellin χ Y) (componentMellin χ X) t ξ).re)/2 =
      Real.cos (t*ξ) * componentWeight χ X Y ξ := by
  simp only [shiftPair,Complex.div_ofReal_re,componentWeight,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,phase_re]
  ring

theorem averaged_factor (hx : Ready M X) (hy : Ready M Y) (χ : DirichletCharacter ℂ M)
    (t : ℝ) :
    (profileAt χ X Y t + profileAt χ Y X t)/2 =
      ∫ ξ, factorAt t ξ * componentWeight χ X Y ξ := by
  have h := wave_pair hx hy χ t
  have k := wave_pair hy hx χ t
  let p (X Y : Profile ℕ) (ξ : ℝ) :=
    (shiftPair (componentMellin χ X) (componentMellin χ Y) t ξ).re
  have hp : Integrable (p X Y) := h.1.re
  have hq : Integrable (p Y X) := k.1.re
  rw [h.2,k.2, ← mul_add, ← integral_add hp hq, mul_div_assoc, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [show (p X Y ξ + p Y X ξ)/2 = _ from phase_symm χ X Y t ξ,
    factorAt,mul_assoc]

theorem direct_formula (hx : Ready M X) (hy : Ready M Y) (χ : DirichletCharacter ℂ M)
    (t : ℝ) :
    directMean (componentWeight χ X Y) t =
      (Real.exp (-t)*massAt χ X Y - (profileAt χ X Y t + profileAt χ Y X t)/2) /
        (1-Real.exp (-t)) := by
  have hw := weight_integrable hx hy χ
  simp only [directMean,directAt,div_mul_eq_mul_div,sub_mul]
  rw [integral_div,integral_sub (hw.const_mul _) (factor_int hw t),
    integral_const_mul,mass_integral hx hy,averaged_factor hx hy]

theorem reflected_formula (hx : Ready M X) (hy : Ready M Y) (χ : DirichletCharacter ℂ M)
    (t : ℝ) :
    reflectedMean (componentWeight χ X Y) t =
      ((profileAt χ X Y t + profileAt χ Y X t)/2)/(1+Real.exp (-t)) := by
  simp only [reflectedMean,reflectedAt,div_mul_eq_mul_div]
  rw [integral_div,averaged_factor hx hy]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms phase_symm
#print axioms averaged_factor
#print axioms direct_formula
#print axioms reflected_formula
