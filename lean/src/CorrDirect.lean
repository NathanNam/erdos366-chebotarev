import CorrBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Spectral93 MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem direct_low (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    IntervalIntegrable (reg (ramp a b)) volume 0 (a/b) ∧
    (∫ u in (0:ℝ)..(a/b), reg (ramp a b) u) = (b-a) * Real.log (1/(1-a/b)) := by
  have hb := ha.trans hab
  have hpos := div_pos ha hb
  have hlt : a/b < 1 := (div_lt_one hb).mpr hab
  have he : EqOn (reg (ramp a b)) (fun u => (b-a) * (1-u)⁻¹) (uIoo 0 (a/b)) := by
    rw [uIoo_of_le hpos.le]
    intro u hu
    have hu0 := hu.1
    have hu1 := sub_pos.mpr (hu.2.trans hlt)
    have hsmall := (lt_div_iff₀ hb).mp hu.2
    simp only [reg,ramp,one_mul,max_eq_right (sub_nonneg.mpr hab.le),
      max_eq_left (sub_nonpos.mpr hsmall.le),sub_zero]
    field_simp
  rw [intervalIntegrable_congr_uIoo he,integral_congr_uIoo he]
  constructor
  · apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    apply (continuous_const.sub continuous_id).continuousOn.inv₀
    intro u hu
    rw [uIcc_of_le hpos.le] at hu
    exact (sub_pos.mpr (hu.2.trans_lt hlt)).ne'
  · rw [intervalIntegral.integral_const_mul,integral_comp_sub_left (fun t : ℝ => t⁻¹) 1,sub_zero,
      integral_inv_of_pos (sub_pos.mpr hlt) zero_lt_one]

theorem direct_high (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    IntervalIntegrable (reg (ramp a b)) volume (a/b) 1 ∧
    (∫ u in (a/b)..(1:ℝ), reg (ramp a b) u) = a * Real.log (1/(a/b)) := by
  have hb := ha.trans hab
  have hpos := div_pos ha hb
  have hlt : a/b < 1 := (div_lt_one hb).mpr hab
  have he : EqOn (reg (ramp a b)) (fun u => a * u⁻¹) (uIoo (a/b) 1) := by
    rw [uIoo_of_le hlt.le]
    intro u hu
    have hu0 := hpos.trans hu.1
    have hu1 := sub_pos.mpr hu.2
    have hlarge := (div_lt_iff₀ hb).mp hu.1
    simp only [reg,ramp,one_mul,max_eq_right (sub_nonneg.mpr hab.le),
      max_eq_right (sub_nonneg.mpr hlarge.le)]
    field_simp
    ring
  rw [intervalIntegrable_congr_uIoo he,integral_congr_uIoo he]
  constructor
  · apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro u hu
    rw [uIcc_of_le hlt.le] at hu
    exact (hpos.trans_le hu.1).ne'
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hpos zero_lt_one]

theorem direct (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (reg (ramp a b)) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, reg (ramp a b) u) = J a b := by
  by_cases hab : a < b
  · obtain ⟨hl,el⟩ := direct_low a b ha hab
    obtain ⟨hr,er⟩ := direct_high a b ha hab
    refine ⟨hl.trans hr,?_⟩
    rw [← integral_add_adjacent_intervals hl hr, el, er, J, ite_eq_left hab]
    have hd := sub_pos.mpr hab
    rw [show 1-a/b=(b-a)/b by field_simp,one_div,one_div,Real.log_inv,Real.log_inv,
      Real.log_div hd.ne' hb.ne',Real.log_div ha.ne' hb.ne']
    unfold F
    ring
  · have he : EqOn (reg (ramp a b)) (fun _ => 0) (uIoo 0 1) := by
      rw [uIoo_of_le zero_le_one]
      intro u hu
      have hle := le_of_not_gt hab
      have hsmall : u*b ≤ a := (mul_le_of_le_one_left hb.le hu.2.le).trans hle
      simp [reg,ramp,max_eq_left (sub_nonpos.mpr hle),max_eq_left (sub_nonpos.mpr hsmall)]
    rw [intervalIntegrable_congr_uIoo he,integral_congr_uIoo he,J,ite_eq_right hab]
    simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms direct_low
#print axioms direct_high
#print axioms direct
