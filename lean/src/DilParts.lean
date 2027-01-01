import DilPartsBound

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory Set
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {p : ℝ → ℂ} {C x : ℝ}

/-- Integration by parts on a half-line via Fubini on x < u < v.
The absolute integral is exactly half the integral of ‖p(u) / u²‖.
This proof requires no pointwise differentiability of the primitive. -/
theorem cell_tail_formula (hp : GoodShift p C) (hb : ∀ v : ℝ, 0 < v → ‖p v‖ ≤ 1)
    (hx : 0 < x) :
    cellTail p x = -prim p x / (x:ℂ)^2 + 2 * (∫ v in Ioi x, prim p v / (v:ℂ)^3) := by
  let F (u v : ℝ) := (Ioi u).indicator (fun t : ℝ => p u * ((t:ℂ)^3)⁻¹) v
  let ν := volume.restrict (Ioi x)
  have hm : AEStronglyMeasurable (Function.uncurry F) (ν.prod ν) := by
    have hm' : AEStronglyMeasurable (fun z : ℝ × ℝ => p z.1 * ((z.2:ℂ)^3)⁻¹)
        (ν.prod ν) := (shift_meas hp hx).comp_fst.mul
          (Measurable.aestronglyMeasurable (by fun_prop))
    exact hm'.indicator (show MeasurableSet {z : ℝ × ℝ | z.1 < z.2} from
      measurableSet_lt measurable_fst measurable_snd)
  have hi : Integrable (Function.uncurry F) (ν.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
    · unfold ν
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact ((cube_tail_C hx).1.integrable.const_mul (p u)).indicator measurableSet_Ioi
    · refine ((cell_tail_int hp hb hx).integrable.norm.div_const 2).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 := hx.trans hu
      change ‖p u / (u:ℂ)^2‖ / 2 = ∫ v in Ioi x, ‖F u v‖
      simp only [F,norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (show x ≤ u from le_of_lt hu))]
      have he : EqOn (fun v : ℝ => ‖p u * ((v:ℂ)^3)⁻¹‖)
          (fun v => ‖p u‖ * (v^3)⁻¹) (Ioi u) := by
        intro v hv
        simp only [norm_mul,norm_inv,norm_pow,Complex.norm_real,
          Real.norm_of_nonneg (hu0.trans hv).le]
      rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
        (cube_tail hu0).2,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu0.le]
      ring
  have hleft : (∫ u in Ioi x, ∫ v in Ioi x, F u v) = cellTail p x / 2 := by
    rw [cellTail,← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 := hx.trans hu
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (show x ≤ u from le_of_lt hu)),
      integral_const_mul,(cube_tail_C hu0).2]
    ring
  have hright : (∫ v in Ioi x, ∫ u in Ioi x, F u v) =
      (∫ v in Ioi x, prim p v / (v:ℂ)^3) - prim p x * (1/(2*(x:ℂ)^2)) := by
    rw [← (cube_tail_C hx).2,← integral_const_mul,
      ← integral_sub (prim_tail hp hx).1 ((cube_tail_C hx).1.integrable.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv0 := hx.trans hv
    have he : (fun u => F u v) =
        (Iio v).indicator (fun u => p u * ((v:ℂ)^3)⁻¹) := by
      funext u
      simp only [F,indicator_apply,mem_Ioi,mem_Iio]
    dsimp only
    rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,integral_mul_const,
      ← intervalIntegral.integral_of_le (show x ≤ v from le_of_lt hv)]
    have hd := intervalIntegral.integral_add_adjacent_intervals
      (hp.int 0 x le_rfl hx.le) (hp.int x v hx.le hv0.le)
    rw [prim,prim,← hd]
    ring
  have h := integral_integral_swap (f := F) hi
  change (∫ u in Ioi x, ∫ v in Ioi x, F u v) = ∫ v in Ioi x, ∫ u in Ioi x, F u v at h
  rw [hleft,hright] at h
  linear_combination 2*h

theorem cell_tail_bound (hp : GoodShift p C) (hb : ∀ v : ℝ, 0 < v → ‖p v‖ ≤ 1)
    (hx : 0 < x) : ‖cellTail p x‖ ≤ 2 * C / x^2 := by
  have h : ‖prim p x‖ ≤ C :=
    (hp.bound _ hx.le).trans (mul_le_of_le_one_right hp.nonneg (min_le_right _ _))
  rw [cell_tail_formula hp hb hx]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.le,norm_mul,
    Complex.norm_ofNat]
  exact (add_le_add (div_le_div_of_nonneg_right h (sq_nonneg x))
    (mul_le_mul_of_nonneg_left (prim_tail hp hx).2 (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by ring)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms cell_tail_formula
#print axioms cell_tail_bound
