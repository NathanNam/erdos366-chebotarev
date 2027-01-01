import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory Complex
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem pole_cont (A : ℂ) (c b : ℝ) (hb : b ≠ 1) :
    Continuous (fun t : ℝ => A / ((b:ℂ)+(t:ℂ)*I-1)^2 + (c:ℂ)/((b:ℂ)+(t:ℂ)*I-1)) := by
  have hn (t : ℝ) : (b:ℂ)+(t:ℂ)*I-1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    exact sub_ne_zero.mpr hb he
  have h : Continuous (fun t : ℝ => (b:ℂ)+(t:ℂ)*I-1) := by fun_prop
  exact (continuous_const.div (h.pow 2) (fun t => pow_ne_zero _ (hn t))).add
    (continuous_const.div h hn)

theorem pole_interval (A : ℂ) (c b : ℝ) (hb : b ≠ 1) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => A / ((b:ℂ)+(t:ℂ)*I-1)^2 +
      (c:ℂ)/((b:ℂ)+(t:ℂ)*I-1)) volume (-T) T :=
  (pole_cont A c b hb).intervalIntegrable _ _

theorem pole_primitive (A : ℂ) (c b : ℝ) (hb : b ≠ 1) (t : ℝ) :
    HasDerivAt (fun u => (A.re*u-A.im*(b-1))/((b-1)^2+u^2) + c*Real.arctan (u/(b-1)))
      (A / ((b:ℂ)+(t:ℂ)*I-1)^2 + (c:ℂ)/((b:ℂ)+(t:ℂ)*I-1)).re t := by
  let z := (b:ℂ)+(t:ℂ)*I-1
  have hx : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hd : 0 < (b-1)^2+t^2 := by positivity
  have he : normSq z = (b-1)^2+t^2 := by simp [normSq_apply,z,sq]
  have ha := (((hasDerivAt_id' t).const_mul A.re).sub_const (A.im*(b-1))).div
    (((hasDerivAt_id' t).pow 2).const_add ((b-1)^2)) hd.ne'
  have hg := ((Real.hasDerivAt_arctan (t/(b-1))).comp t
    ((hasDerivAt_id' t).div_const (b-1))).const_mul c
  convert! ha.add hg using 1
  change (A/z^2 + (c:ℂ)/z).re = _
  rw [add_re,div_re,div_re,map_pow,he]
  have hz : z^2 = z*z := sq _
  rw [hz]
  simp [z]
  field_simp
  ring

/-- The double pole contributes only an endpoint term to the real part. -/
theorem pole_finite (A : ℂ) (c b : ℝ) (hb : b ≠ 1) (T : ℝ) :
    (∫ t in -T..T, A / ((b:ℂ)+(t:ℂ)*I-1)^2 + (c:ℂ)/((b:ℂ)+(t:ℂ)*I-1)).re =
      2*A.re*(T / ((b-1)^2+T^2)) + 2*c*Real.arctan (T/(b-1)) := by
  have h := intervalIntegral.intervalIntegral_re (pole_interval A c b hb T)
  change (∫ t in -T..T, (A / ((b:ℂ)+(t:ℂ)*I-1)^2 + (c:ℂ)/((b:ℂ)+(t:ℂ)*I-1)).re) = _ at h
  refine h.symm.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => pole_primitive A c b hb t)
    ((Complex.continuous_re.comp (pole_cont A c b hb)).intervalIntegrable _ _),
    neg_sq,neg_div,Real.arctan_neg]
  ring

theorem pole_vertical (A : ℂ) (c b : ℝ) (hb : b ≠ 1) :
    Tendsto (fun T : ℝ => (∫ t in -T..T, A / ((b:ℂ)+(t:ℂ)*I-1)^2 +
      (c:ℂ)/((b:ℂ)+(t:ℂ)*I-1)).re) atTop
      (𝓝 (if 1 < b then Real.pi*c else -(Real.pi*c))) := by
  simp_rw [pole_finite A c b hb]
  have hz : Tendsto (fun T : ℝ => T / ((b-1)^2+T^2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      rw [← one_div,div_le_div_iff₀ (by positivity) hT]
      nlinarith [sq_nonneg (b-1)]
  have hi := (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop)
  rcases lt_or_gt_of_ne hb with h|h
  · have ht := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (hi.atTop_div_const_of_neg (sub_neg.mpr h))
    rw [ite_eq_right h.not_gt]
    convert! ((hz.const_mul (2*A.re)).add (ht.const_mul (2*c))) using 2
    ring
  · have ht := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (hi.atTop_div_const (sub_pos.mpr h))
    rw [ite_eq_left h]
    convert! ((hz.const_mul (2*A.re)).add (ht.const_mul (2*c))) using 2
    ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pole_cont
#print axioms pole_interval
#print axioms pole_primitive
#print axioms pole_finite
#print axioms pole_vertical
