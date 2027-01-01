import CorrBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open MeasureTheory Spectral93
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem far_zero (a b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (hle : t*b ≤ a) :
    IntervalIntegrable (refK (ramp a b)) volume 0 t ∧
    (∫ u in (0:ℝ)..t, refK (ramp a b) u) = 0 := by
  have zero (u : ℝ) (hu : u ≤ t) : refK (ramp a b) u = 0 := by
    have h := (mul_le_mul_of_nonneg_right hu hb.le).trans hle
    simp only [refK,ramp,max_eq_left (sub_nonpos.mpr h),zero_div]
  have hi : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 t := intervalIntegrable_const
  constructor
  · apply hi.congr
    intro u hu
    rw [Set.uIoc_of_le ht] at hu
    exact (zero u hu.2).symm
  · have h : (∫ u in (0:ℝ)..t, refK (ramp a b) u) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      exact zero u hu.2
    rw [h]
    simp

theorem far_upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    IntervalIntegrable (refK (ramp a b)) volume (a/b) 1 ∧
    (∫ u in (a/b)..1, refK (ramp a b) u) = F a + F b - F (a+b) + (a+b)*Real.log 2 := by
  have ht := div_pos ha hb
  have hl : a/b ≤ 1 := (div_lt_one hb).mpr hab |>.le
  let k := fun u : ℝ => (a+b)*(1+u)⁻¹ - a*u⁻¹
  have he (u : ℝ) (hu : a/b ≤ u) : refK (ramp a b) u = k u := by
    have hp := ht.trans_le hu
    have he := sub_nonneg.mpr ((div_le_iff₀ hb).mp hu)
    unfold k refK ramp
    rw [max_eq_right he]
    field_simp
    ring
  have hi : IntervalIntegrable (fun u : ℝ => (1+u)⁻¹) volume (a/b) 1 := by
    apply ContinuousOn.intervalIntegrable
    refine (continuousOn_const.add continuousOn_id).inv₀ ?_
    intro u hu
    rw [Set.uIcc_of_le hl] at hu
    exact (add_pos zero_lt_one (ht.trans_le hu.1)).ne'
  have hj : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (a/b) 1 := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_id.inv₀ ?_
    intro u hu
    rw [Set.uIcc_of_le hl] at hu
    exact (ht.trans_le hu.1).ne'
  constructor
  · have hk : IntervalIntegrable k volume (a/b) 1 := (hi.const_mul (a+b)).sub (hj.const_mul a)
    apply hk.congr
    intro u hu
    rw [Set.uIoc_of_le hl] at hu
    exact (he u hu.1.le).symm
  · have h : (∫ u in (a/b)..1, refK (ramp a b) u) = ∫ u in (a/b)..1, k u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hl] at hu
      exact he u hu.1
    rw [h]
    unfold k
    rw [intervalIntegral.integral_sub (hi.const_mul (a+b)) (hj.const_mul a),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (1:ℝ),
      integral_inv_of_pos (add_pos zero_lt_one ht) (add_pos zero_lt_one zero_lt_one),
      integral_inv_of_pos ht zero_lt_one]
    rw [one_add_one_eq_two, Real.log_div (by norm_num) (add_pos zero_lt_one ht).ne',
      Real.log_div one_ne_zero ht.ne',Real.log_one,
      show 1 + a/b = (a+b)/b by field_simp; ring,
      Real.log_div (add_pos ha hb).ne' hb.ne',Real.log_div ha.ne' hb.ne']
    unfold F
    ring

theorem far (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (refK (ramp a b)) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, refK (ramp a b) u) = Jplus a b := by
  unfold Jplus
  split_ifs with hab
  · obtain ⟨hi, hz⟩ := far_zero a b (a/b) hb (div_pos ha hb).le (div_mul_cancel₀ a hb.ne').le
    obtain ⟨hj, he⟩ := far_upper a b ha hb hab
    refine ⟨hi.trans hj, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,hz,zero_add,he]
  · exact far_zero a b 1 hb zero_le_one (by simpa only [one_mul] using le_of_not_gt hab)

theorem Jplus_add (a b : ℝ) (ha : 0 < a) (_hb : 0 < b) :
    Jplus a b + Jplus b a = F a + F b - F (a+b) + (a+b)*Real.log 2 := by
  rcases lt_trichotomy a b with h | h | h
  · simp [Jplus,h,not_lt_of_ge h.le]
  · subst b
    simp only [Jplus,lt_self_iff_false,ite_false,zero_add,F]
    rw [← two_mul a,Real.log_mul (by norm_num) ha.ne']
    ring
  · rw [Jplus,Jplus,ite_eq_right (not_lt_of_ge h.le),ite_eq_left h,zero_add, add_comm b a,add_comm (F b)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms far_zero
#print axioms far_upper
#print axioms far
#print axioms Jplus_add
