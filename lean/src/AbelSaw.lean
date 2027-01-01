import AbelBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {u : ℝ}

/-- On any interval above one, the reciprocal-weight integral is controlled
by the value of the weight at the lower endpoint. -/
theorem saw_recip_bound (hu : 0 < u) (a : ℝ) {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    IntervalIntegrable (fun t => t⁻¹ * saw (u*t+a)) volume x y ∧
    |∫ t in x..y, t⁻¹ * saw (u*t+a)| ≤ x⁻¹ * (u⁻¹/8) := by
  have hx0 := zero_lt_one.trans_le hx
  have hi := saw_linear_interval hu a x y
  constructor
  · refine hi.continuousOn_mul ?_
    rw [Set.uIcc_of_le hy]
    exact continuousOn_id.inv₀ (fun _ ht => (hx0.trans_le ht.1).ne')
  have hw : AntitoneOn (fun t : ℝ => t⁻¹) (Set.Icc x y) := by
    intro r hr t _ hrt
    exact inv_anti₀ (hx0.trans_le hr.1) hrt
  obtain ⟨c,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hy
    (inv_nonneg.mpr (hx0.trans_le hy).le) hw hi
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hx0)]
  exact mul_le_mul_of_nonneg_left (saw_linear_bound hu a x c) (inv_pos.mpr hx0).le

/-- A single limiting constant suffices for every upper endpoint. -/
theorem saw_recip_limit (hu : 0 < u) (a : ℝ) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∫ t in (1:ℝ)..x, t⁻¹ * saw (u*t+a)) - K| ≤ x⁻¹ * (u⁻¹/8) := by
  let f (x : ℝ) := ∫ t in (1:ℝ)..x, t⁻¹ * saw (u*t+a)
  have hd (x y : ℝ) (hx : 1 ≤ x) (hy : x ≤ y) : dist (f y) (f x) ≤ x⁻¹ * (u⁻¹/8) := by
    unfold f
    rw [Real.dist_eq,← intervalIntegral.integral_add_adjacent_intervals
      (saw_recip_bound hu a le_rfl hx).1 (saw_recip_bound hu a hx hy).1,add_sub_cancel_left]
    exact (saw_recip_bound hu a hx hy).2
  have lim : ∃ K : ℝ, Tendsto f atTop (𝓝 K) := by
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchySeq_iff'.mpr ?_)
    intro ε hε
    let x := max 1 ((u⁻¹/8)/ε + 1)
    have hx : 1 ≤ x := le_max_left _ _
    have he : x⁻¹ * (u⁻¹/8) < ε := by
      rw [inv_mul_eq_div,div_lt_iff₀ (zero_lt_one.trans_le hx),mul_comm ε,← div_lt_iff₀ hε]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    exact ⟨x,fun y hy => (hd x y hx hy).trans_lt he⟩
  obtain ⟨K,hK⟩ := lim
  refine ⟨K,fun x hx => ?_⟩
  rw [← Real.dist_eq,dist_comm]
  apply le_of_tendsto (hK.dist (tendsto_const_nhds (x := f x)))
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hd x y hx hy

/-- The increasing logarithm costs only its endpoint value by the
second mean value theorem, including intervals with left endpoint one. -/
theorem saw_log_bound (hu : 0 < u) (a : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t => -saw (u*t+a) * Real.log t) volume 1 x ∧
    |∫ t in (1:ℝ)..x, -saw (u*t+a) * Real.log t| ≤ Real.log x * (u⁻¹/8) := by
  have hi := saw_linear_interval hu a 1 x
  constructor
  · refine hi.neg.mul_continuousOn ?_
    rw [Set.uIcc_of_le hx]
    exact continuousOn_id.log (fun _ ht => (zero_lt_one.trans_le ht.1).ne')
  have hw : MonotoneOn Real.log (Set.Icc 1 x) :=
    fun _ hr _ _ hrt => Real.log_le_log (zero_lt_one.trans_le hr.1) hrt
  obtain ⟨c,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hx
    (Real.log_nonneg le_rfl) hw hi
  simp only [neg_mul,mul_comm (saw _),intervalIntegral.integral_neg,abs_neg]
  rw [he,abs_mul,abs_of_nonneg (Real.log_nonneg hx)]
  exact mul_le_mul_of_nonneg_left (saw_linear_bound hu a c x) (Real.log_nonneg hx)

theorem saw_mean (hu : 0 < u) (a : ℝ) : ∃ K : ℝ, LogMean (sawError u a) K := by
  obtain ⟨K,hK⟩ := saw_recip_limit hu a
  let g (t : ℝ) := ∫ v in (1:ℝ)..t, v⁻¹ * saw (u*v+a)
  have hi (x : ℝ) (hx : 1 ≤ x) : IntervalIntegrable g volume 1 x :=
    (intervalIntegral.continuousOn_primitive_interval'
      (saw_recip_bound hu a le_rfl hx).1 Set.left_mem_uIcc).intervalIntegrable
  refine ⟨K,fun x hx => (saw_log_bound hu a hx).1.add (hi x hx),2 * (u⁻¹/8),
    by positivity,fun x hx => ?_⟩
  have hx0 := zero_lt_one.trans_le hx
  have hi' : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans_le ht.1).ne')
  have hk : |∫ t in (1:ℝ)..x, g t - K| ≤ Real.log x * (u⁻¹/8) := by
    rw [← Real.norm_eq_abs]
    have hd := hi'.mul_const (u⁻¹/8)
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le hx
      (Eventually.of_forall fun t ht => by rw [Real.norm_eq_abs]; exact hK t ht.1.le) hd)
    rw [intervalIntegral.integral_mul_const,integral_inv_of_pos zero_lt_one hx0,div_one]
  change |∫ t in (1:ℝ)..x, -saw (u*t+a) * Real.log t + g t - K| ≤ _
  simp only [add_sub_assoc]
  rw [intervalIntegral.integral_add (saw_log_bound hu a hx).1
    ((hi x hx).sub intervalIntegrable_const)]
  exact ((abs_add_le _ _).trans (add_le_add (saw_log_bound hu a hx).2 hk)).trans
    (by linarith [show 0 < u⁻¹ by positivity])

theorem saw_mean_zero (hu : 0 < u) (a : ℝ) : LogMean (fun v => saw (u*v+a)) 0 := by
  refine ⟨fun x _ => saw_linear_interval hu a 1 x,u⁻¹/8,by positivity,fun x hx => ?_⟩
  simp only [sub_zero]
  exact (saw_linear_bound hu a 1 x).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.log_nonneg hx)))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms saw_recip_bound
#print axioms saw_recip_limit
#print axioms saw_log_bound
#print axioms saw_mean
#print axioms saw_mean_zero
