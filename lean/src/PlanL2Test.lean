import Mathlib.Analysis.Fourier.LpSpace

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open MeasureTheory FourierTransform SchwartzMap
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {f g : ℝ → ℂ}

/-- Test the ordinary transform against a Schwartz function before comparing distributions. -/
theorem fourier_pair_test (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, φ x • 𝓕 (hf₂.toLp f) x) = ∫ x, φ x • 𝓕 f x := by
  calc
    _ = Lp.toTemperedDistribution (𝓕 (hf₂.toLp f)) φ := (Lp.toTemperedDistribution_apply _ _).symm
    _ = (hf₂.toLp f : 𝓢'(ℝ, ℂ)) (𝓕 φ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ x, (𝓕 φ) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner φ.integrable hf

/-- For integrable square-integrable inputs the two Fourier transforms agree almost everywhere. -/
theorem fourier_pair_ae (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    (fun x => 𝓕 (hf₂.toLp f) x) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro φ hs hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hs' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa using fourier_pair_test hf hf₂ (hc'.toSchwartzMap hs')

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms fourier_pair_test
#print axioms fourier_pair_ae
