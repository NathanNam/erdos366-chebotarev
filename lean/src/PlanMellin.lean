import PlanBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset MeasureTheory FourierTransform
open scoped Classical RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M : ℕ}

/-- The axis amplitude separates from the normalized character sum. -/
theorem wave_factor (χ : DirichletCharacter ℂ M) (X : Profile ℕ) (w : ℝ) :
    wave χ X w = (Real.exp (-w/2) : ℂ) *
      ((∑ b ∈ Ico 1 M, χ (b : ZMod M) * (X b (Real.exp w) : ℂ)) / ((M:ℂ)-1)) := by
  rw [wave, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [axisC, axis, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm]

/-- The critical-line power uses the real logarithm at positive arguments. -/
theorem exp_center_cpow (ξ w : ℝ) :
    (Real.exp w : ℂ) ^ (-center ξ) =
      (Real.fourierChar (-⟪w, ξ / (2*Real.pi)⟫) : ℂ) * (Real.exp (-w/2) : ℂ) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h : 2 * Real.pi * (-(w * (ξ / (2*Real.pi)))) = -w * ξ := by field_simp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero w)),
    ← Complex.ofReal_log (Real.exp_pos w).le, Real.log_exp, center,
    Real.fourierChar_apply, Real.inner_apply, h, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The logarithmic substitution cancels the Mellin denominator exactly. -/
theorem mellin_axis (χ : DirichletCharacter ℂ M) (X : Profile ℕ) (ξ w : ℝ) :
    Real.exp w • (((∑ b ∈ Ico 1 M, χ (b : ZMod M) * (X b (Real.exp w) : ℂ)) /
      ((M:ℂ)-1)) * ((Real.exp w : ℂ) ^ (-center ξ)) / (Real.exp w : ℂ)) =
      Real.fourierChar (-⟪w, ξ / (2*Real.pi)⟫) • wave χ X w := by
  rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero w)),
    exp_center_cpow, Circle.smul_def, smul_eq_mul, wave_factor]
  ring

theorem mellin_integrable_iff (χ : DirichletCharacter ℂ M) (X : Profile ℕ) (ξ : ℝ) :
    IntegrableOn (fun v : ℝ =>
      ((∑ b ∈ Ico 1 M, χ (b : ZMod M) * (X b v:ℂ)) / ((M:ℂ)-1)) *
        ((v:ℂ) ^ (-center ξ)) / v) (Set.Ioi (0:ℝ)) ↔ Integrable (wave χ X) := by
  rw [← integrable_comp_exp]
  simp_rw [mellin_axis]
  exact Real.fourierIntegral_convergent_iff _

theorem mellin_fourier (χ : DirichletCharacter ℂ M) (X : Profile ℕ) (ξ : ℝ) :
    componentMellin χ X ξ = 𝓕 (wave χ X) (ξ/(2*Real.pi)) := by
  rw [componentMellin, ← integral_comp_exp, Real.fourier_eq]
  simp_rw [mellin_axis]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms wave_factor
#print axioms exp_center_cpow
#print axioms mellin_axis
#print axioms mellin_integrable_iff
#print axioms mellin_fourier
