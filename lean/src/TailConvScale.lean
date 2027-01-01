import TailRate
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

/-- The normalized dilation preserves both integral and absolute integral. -/
def scaleKernel (f : ℝ → ℂ) (n : ℕ) (v : ℝ) : ℂ :=
  ((n:ℝ)⁻¹ : ℝ) • f ((n:ℝ)⁻¹ * v)

theorem scale_integral {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0)) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (scaleKernel f n) (Set.Ioi 0) ∧
    (∫ v in Set.Ioi 0, scaleKernel f n v) = (∫ v in Set.Ioi 0, f v) ∧
    (∫ v in Set.Ioi 0, ‖scaleKernel f n v‖) = ∫ v in Set.Ioi 0, ‖f v‖ := by
  have hp : 0 < (n:ℝ)⁻¹ := by positivity
  have hi := integrableOn_Ioi_comp_mul_left_iff f 0 hp
  rw [mul_zero] at hi
  refine ⟨((hi.mpr hf).integrable.smul ((n:ℝ)⁻¹)),?_,?_⟩
  · simp only [scaleKernel,integral_smul,integral_comp_mul_left_Ioi' f 0 hp,mul_zero]
  · simp only [scaleKernel,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
      integral_const_mul]
    simpa only [smul_eq_mul,mul_zero] using integral_comp_mul_left_Ioi' (fun x => ‖f x‖) 0 hp

theorem kernel_sum_integrable {F : ℕ → ℝ → ℂ}
    (hi : ∀ n, IntegrableOn (F n) (Set.Ioi 0))
    (hs : Summable (fun n => ∫ v in Set.Ioi 0, ‖F n v‖)) :
    IntegrableOn (fun v => ∑' n, F n v) (Set.Ioi 0) := by
  refine ⟨(AEMeasurable.tsum (fun n => (hi n).aemeasurable)).aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt
    (lintegral_mono (fun v => enorm_tsum_le_tsum_enorm (f:=fun n => F n v))) ?_
  rw [lintegral_tsum (fun n => (hi n).aemeasurable.enorm)]
  convert! hs.tsum_ofReal_lt_top with n
  rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm]
  · simp_rw [ofReal_norm]
  · exact ae_of_all _ fun _ => norm_nonneg _

theorem scaled_LSeries {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun v => ∑' n, LSeries.term a s n * scaleKernel f n v) (Set.Ioi 0) ∧
    (∫ v in Set.Ioi 0, ∑' n, LSeries.term a s n * scaleKernel f n v) =
      LSeries a s * ∫ v in Set.Ioi 0, f v := by
  let F := fun (n : ℕ) (v : ℝ) => LSeries.term a s n * scaleKernel f n v
  have hi (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [F]
    exact ((scale_integral hf hn).1.integrable.const_mul _)
  have hsum : Summable (fun n => ∫ v in Set.Ioi 0, ‖F n v‖) := by
    refine Summable.congr ((show Summable (LSeries.term a s) from ha).norm.mul_right
      (∫ v in Set.Ioi 0, ‖f v‖)) ?_
    intro n
    rcases eq_or_ne n 0 with rfl|hn
    · simp [F]
    simp only [F,norm_mul,integral_const_mul,(scale_integral hf hn).2.2]
  refine ⟨kernel_sum_integrable hi hsum,?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi hsum,LSeries,← tsum_mul_right]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl|hn
  · simp [F]
  simp only [F,integral_const_mul,(scale_integral hf hn).2.1]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms scaleKernel
#print axioms scale_integral
#print axioms kernel_sum_integrable
#print axioms scaled_LSeries
