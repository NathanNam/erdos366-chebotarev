import AbelBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory Set
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {f : ℝ → ℂ} {s : ℂ}

/-- Integrate over the triangle 0 < t < x with x the outer variable. -/
def lowerStrip (s : ℂ) (f : ℝ → ℂ) (x t : ℝ) :=
  (Ioi t).indicator (fun v : ℝ => (v:ℂ)^(-(s+1)-1) * f t) x

/-- The integral and its absolute majorant after the change in order. -/
theorem lower_strip (f : ℝ → ℂ) (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => lowerStrip s f x t) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), lowerStrip s f x t) = ((t:ℂ)^(-s-1) • f t)/(s+1) ∧
    (∫ x in Ioi (0:ℝ), ‖lowerStrip s f x t‖) = ‖(t:ℂ)^(-s-1) • f t‖ / (s.re+1) := by
  have ha : (-(s+1)-1).re < -1 := by
    rw [Complex.sub_re,Complex.neg_re,Complex.add_re,Complex.one_re]
    linarith
  have hsub : Ioi t ⊆ Ioi 0 := Ioi_subset_Ioi ht.le
  unfold lowerStrip
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioi,IntegrableOn,
    Measure.restrict_restrict_of_subset hsub]
  refine ⟨(integrableOn_Ioi_cpow_of_lt ha ht).integrable.mul_const _,?_,?_⟩
  · rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset hsub,
      integral_mul_const,integral_Ioi_cpow_of_lt ha ht,sub_add_cancel,neg_div_neg_eq,
      show -(s+1) = -s-1 by ring,smul_eq_mul]
    ring
  · simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset hsub]
    have he : EqOn (fun x : ℝ => ‖(x:ℂ)^(-(s+1)-1)*f t‖)
        (fun x : ℝ => x ^ (-(s+1)-1).re * ‖f t‖) (Ioi t) := by
      intro x hx
      simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (ht.trans hx)]
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_mul_const,
      integral_Ioi_rpow_of_lt ha ht,Complex.sub_re,Complex.one_re,sub_add_cancel,
      Complex.neg_re,neg_div_neg_eq,Complex.add_re,Complex.one_re,
      norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.neg_re,
      Complex.one_re,show -(s.re+1) = -s.re-1 by ring]
    ring

theorem lower_product (hs : 0 < s.re) (hf : MellinConvergent f (-s))
    (hi : ∀ x : ℝ, 0 < x → IntervalIntegrable f volume 0 x) :
    Integrable (Function.uncurry (lowerStrip s f))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    have he : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) ((n:ℝ)+1) := by
      ext t
      simp only [mem_Ioi,mem_iUnion,mem_Ioc]
      exact ⟨fun h => ⟨⌈t⌉₊,h,(Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)⟩,
        fun ⟨_,h,_⟩ => h⟩
    rw [he,aestronglyMeasurable_iUnion_iff]
    exact fun n => (hi _ (by positivity)).1.aestronglyMeasurable
  have hm : AEStronglyMeasurable (Function.uncurry (lowerStrip s f))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have he : Function.uncurry (lowerStrip s f) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => (p.1:ℂ)^(-(s+1)-1) * f p.2) := by
      funext p
      rfl
    rw [he]
    have hpow : Measurable (fun p : ℝ × ℝ => (p.1:ℂ)^(-(s+1)-1)) := by fun_prop
    exact (hpow.aestronglyMeasurable.mul hfm.comp_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  refine (integrable_prod_iff' hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (lower_strip f hs ht).1
  · unfold MellinConvergent at hf
    apply (hf.norm.div_const (s.re+1)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (lower_strip f hs ht).2.2.symm

/-- Mellin transform of the primitive starting at zero. Fubini is justified
by the original absolute Mellin integral divided by Re(s)+1. -/
theorem lower_mellin (hs : 0 < s.re) (hf : MellinConvergent f (-s))
    (hi : ∀ x : ℝ, 0 < x → IntervalIntegrable f volume 0 x) :
    HasMellin (prim f) (-(s+1)) (mellin f (-s)/(s+1)) := by
  have h := lower_product hs hf hi
  have he : (fun x => ∫ t in Ioi (0:ℝ), lowerStrip s f x t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => (x:ℂ)^(-(s+1)-1) • prim f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have he' : lowerStrip s f x =
        (Iio x).indicator (fun t => (x:ℂ)^(-(s+1)-1) * f t) := by
      funext t
      simp only [lowerStrip,indicator_apply,mem_Ioi,mem_Iio]
    rw [he',integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,integral_const_mul,prim,
      intervalIntegral.integral_of_le (le_of_lt hx),smul_eq_mul]
  refine ⟨h.integral_prod_left.congr he,?_⟩
  rw [mellin,← integral_congr_ae he,integral_integral_swap h,mellin,← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => (lower_strip f hs ht).2.1

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms lowerStrip
#print axioms lower_strip
#print axioms lower_product
#print axioms lower_mellin
