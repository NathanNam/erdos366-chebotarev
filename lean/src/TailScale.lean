import TailScaleBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def floorRemainder (t : ℝ) := t⁻¹ - floorDensity 1 t

theorem floor_remainder_int :
    IntegrableOn floorRemainder (Set.Ioi 1) := by
  have hm : Measurable floorRemainder :=
    measurable_id.inv.sub (floorDensity_measurable 1)
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    zero_lt_one) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hp : 0 < v := zero_lt_one.trans hv
  have he : floorRemainder v = (v - (⌊v⌋₊:ℝ))/v^2 := by
    rw [floorRemainder,floorDensity,one_mul]
    field_simp
  rw [he,Real.norm_eq_abs,abs_of_nonneg (div_nonneg
    (sub_nonneg.mpr (Nat.floor_le hp.le)) (sq_nonneg v)),Real.rpow_neg hp.le,Real.rpow_two,← one_div]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one v]) (sq_nonneg v)

theorem log_floor_tendsto :
    Tendsto (fun R : ℝ => Real.log R - floorInt 1 R) atTop
      (𝓝 (∫ v in Set.Ioi (1:ℝ), floorRemainder v)) := by
  apply (intervalIntegral_tendsto_integral_Ioi 1 floor_remainder_int
    (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hi : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hR]
    exact continuousOn_id.inv₀ (fun _ hv => (zero_lt_one.trans_le hv.1).ne')
  have hj := (intervalIntegrable_iff_integrableOn_Ico_of_le hR).mpr
    (floor_int zero_lt_one le_rfl hR)
  unfold floorRemainder floorInt
  rw [id_eq,intervalIntegral.integral_sub hi hj,integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR),
    div_one,intervalIntegral.integral_of_le hR,integral_Ico_eq_integral_Ioc]

theorem floor_limit {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun R : ℝ => floorInt a R - a * floorInt 1 R) atTop (𝓝 (a * Real.log a)) := by
  have ht : Tendsto (fun R : ℝ => a*R) atTop atTop := tendsto_id.const_mul_atTop ha
  have h := ((log_floor_tendsto.sub (log_floor_tendsto.comp ht)).add_const
    (Real.log a)).const_mul a
  rw [sub_self,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  simp only [Function.comp_apply,floor_scale ha ha1 hR,
    Real.log_mul ha.ne' (zero_lt_one.trans_le hR).ne']
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms floorRemainder
#print axioms floor_remainder_int
#print axioms log_floor_tendsto
#print axioms floor_limit
