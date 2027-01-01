import PlanPsiUnit
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem psi_difference_integrable {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (psiDifference z s) volume 0 1 :=
  (betaIntegral_convergent (u:=1) (v:=(s:ℂ)) (by simp) hs).sub
    (betaIntegral_convergent (v:=(s:ℂ)) hz hs)

theorem psi_difference_value {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioo (0:ℝ) 1, psiDifference z s x) = 1 / (s:ℂ) - betaIntegral z (s:ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  have he : betaIntegral 1 (s:ℂ) = 1 / (s:ℂ) := by
    rw [betaIntegral_symm,betaIntegral_eval_one_right hs]
  rw [← he, betaIntegral, betaIntegral, ← intervalIntegral.integral_sub
    (betaIntegral_convergent (u:=1) (v:=(s:ℂ)) (by simp) hs)
    (betaIntegral_convergent (v:=(s:ℂ)) hz hs)]
  rfl

theorem psi_unit_value {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Ioo (0:ℝ) 1, psiUnit z x) = digamma z + Real.eulerMascheroniConstant := by
  have h : Tendsto (fun s : ℝ => ∫ x in Ioo (0:ℝ) 1, psiDifference z s x)
      (𝓝[>] 0) (𝓝 (∫ x in Ioo (0:ℝ) 1, psiUnit z x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖psiUnit z x‖)
      ?_ ?_ (psi_unit_integrable hz).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (psi_difference_integrable hz hs)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [psi_factor hx.2,norm_mul,norm_cpow_real]
      apply mul_le_of_le_one_right (norm_nonneg _)
      apply Real.rpow_le_one (norm_nonneg _) _ hs.le
      rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx.2)]
      exact sub_le_self _ hx.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp_rw [psi_factor hx.2]
      have hc : ContinuousAt (fun s : ℝ => psiUnit z x * (1-(x:ℂ))^(s:ℂ)) 0 :=
        continuousAt_const.mul (continuousAt_const.cpow continuous_ofReal.continuousAt
          (by rw [← ofReal_one,← ofReal_sub]; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)))
      simpa only [ofReal_zero,cpow_zero,mul_one] using
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  apply tendsto_nhds_unique h
  refine (psi_beta_limit hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (psi_difference_value hz hs).symm


#print axioms psi_difference_integrable
#print axioms psi_difference_value
#print axioms psi_unit_value

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
