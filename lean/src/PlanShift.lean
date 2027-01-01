import PlanBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Real

def phase (t ξ : ℝ) : ℂ := Complex.exp (((-(t*ξ) : ℝ) : ℂ) * Complex.I)

theorem shift_fourier (g : ℝ → ℂ) (t x : ℝ) :
    𝓕 (fun w => g (w-t)) x = phase t (2*π*x) * 𝓕 g x := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul, ← integral_add_right_eq_self
      (fun w : ℝ => Complex.exp (↑(-2 * π * w * x) * Complex.I) • g (w - t)) t]
  apply integral_congr_ae
  filter_upwards with w
  simp only [add_sub_cancel_right,smul_eq_mul,phase,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem shift_rad (g : ℝ → ℂ) (t ξ : ℝ) :
    𝓕 (fun w => g (w-t)) (ξ/(2*π)) = phase t ξ * 𝓕 g (ξ/(2*π)) := by
  rw [shift_fourier,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

theorem rescale_freq {H : ℝ → ℂ} (h : Integrable H) :
    Integrable (fun ξ => H (ξ/(2*π)) / ((2*π:ℝ):ℂ)) ∧
    (∫ x, H x) = ∫ ξ, H (ξ/(2*π)) / ((2*π:ℝ):ℂ) := by
  have hπ : 0 < 2*π := by positivity
  refine ⟨(h.comp_div hπ.ne').div_const _, ?_⟩
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hπ, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hπ.ne')]

theorem phase_re (t ξ : ℝ) : (phase t ξ).re = Real.cos (t*ξ) := by
  rw [phase,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms phase
#print axioms shift_fourier
#print axioms shift_rad
#print axioms rescale_freq
#print axioms phase_re
