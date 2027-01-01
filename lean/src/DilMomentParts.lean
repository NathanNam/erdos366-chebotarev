import DilUpperDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open Set
open scoped Interval

/-- Integration by parts on the triangle, with no pointwise derivative
assumption on the primitive. -/
theorem moment_parts (p : ℝ → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hp : IntervalIntegrable p volume 1 R) :
    (∫ v in Ioc (1:ℝ) R, (v:ℂ)^((-1:ℂ)-1) • (∫ u in (1:ℝ)..v, p u)) =
      (∫ u in Ioc (1:ℝ) R, p u * (u:ℂ)⁻¹) - (∫ u in (1:ℝ)..R, p u) * (R:ℂ)⁻¹ := by
  let f := fun (u v : ℝ) => (Ioi u).indicator (fun w => p u * ((w:ℂ)^((-1:ℂ)-1))) v
  let ν := volume.restrict (Ioc (1:ℝ) R)
  have h0 := zero_lt_one.trans_le hR
  have hq := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hp
  have hw : IntegrableOn (fun v : ℝ => (v:ℂ)^((-1:ℂ)-1)) (Ioc (1:ℝ) R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      (intervalIntegral.intervalIntegrable_cpow (.inr (notMem_uIcc_of_lt zero_lt_one h0)))
  have hi : Integrable (Function.uncurry f) (ν.prod ν) :=
    (hq.integrable.mul_prod hw.integrable).indicator
      (show MeasurableSet {q : ℝ × ℝ | q.1 < q.2} from measurableSet_lt measurable_fst measurable_snd)
  have hleft : (∫ u in Ioc (1:ℝ) R, ∫ v in Ioc (1:ℝ) R, f u v) =
      (∫ u in Ioc (1:ℝ) R, p u * (u:ℂ)⁻¹) - (∫ u in (1:ℝ)..R, p u) * (R:ℂ)⁻¹ := by
    have hc : ContinuousOn (fun v : ℝ => (v:ℂ)⁻¹) (Icc (1:ℝ) R) :=
      Complex.continuous_ofReal.continuousOn.inv₀ fun _ hv =>
        Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hv.1).ne'
    rw [← uIcc_of_le hR] at hc
    have ht := hp.mul_continuousOn hc
    rw [intervalIntegral.integral_of_le hR,← integral_mul_const,← integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp ht) (hq.integrable.mul_const _)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hn : (-1:ℂ)-1 ≠ -1 := by norm_num
    dsimp only [f]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,Ioc_inter_Ioi,sup_eq_right.mpr hu.1.le,integral_const_mul,
      ← intervalIntegral.integral_of_le hu.2,integral_cpow (.inr ⟨hn,
        notMem_uIcc_of_lt (zero_lt_one.trans hu.1) h0⟩),sub_add_cancel]
    simp only [Complex.cpow_neg,Complex.cpow_one]
    ring
  have hright : (∫ v in Ioc (1:ℝ) R, ∫ u in Ioc (1:ℝ) R, f u v) =
      ∫ v in Ioc (1:ℝ) R, (v:ℂ)^((-1:ℂ)-1) • (∫ u in (1:ℝ)..v, p u) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    have hf : (fun u => f u v) = (Iio v).indicator
        (fun u => p u * ((v:ℂ)^((-1:ℂ)-1))) := by
      funext u
      simp only [f,indicator_apply,Set.mem_Ioi,Set.mem_Iio]
    have he : Iio v ∩ Ioc (1:ℝ) R = Ioo 1 v := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hv.2⟩⟩
    dsimp only
    rw [hf,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      he,← integral_Ioc_eq_integral_Ioo,integral_mul_const,intervalIntegral.integral_of_le hv.1.le,
      smul_eq_mul,mul_comm]
  exact hright.symm.trans ((integral_integral_swap (f:=f) hi).symm.trans hleft)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms moment_parts
