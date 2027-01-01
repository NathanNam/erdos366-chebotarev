import DilTriangle

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Set
variable {z : ℂ} {f : ℝ → ℂ}

theorem tri_int (hf : IntegrableOn f (Ioi 0)) (hz : 0 < z.re) :
    Integrable (Function.uncurry (tri z f))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (tri z f))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have he : Function.uncurry (tri z f) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator
        (fun p => (p.1:ℂ)^(z-1) * (f p.2 / (p.2:ℂ)^z)) := by
      funext p
      rfl
    rw [he]
    apply AEStronglyMeasurable.indicator _ (measurableSet_le measurable_fst measurable_snd)
    have h₁ : Measurable (fun p : ℝ × ℝ => (p.1:ℂ)^(z-1)) := by fun_prop
    have h₂ : Measurable (fun p : ℝ × ℝ => (p.2:ℂ)^z) := by fun_prop
    simp_rw [div_eq_mul_inv]
    exact h₁.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_snd.mul h₂.inv.aestronglyMeasurable)
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (tri_strip f hz ht).1
  · apply (hf.norm.div_const z.re).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (tri_strip f hz ht).2.2.symm

theorem tri_slice (f : ℝ → ℂ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), tri z f x t) =
      (x:ℂ)^(z-1) • ∫ t in Ioi x, f t / (t:ℂ)^z := by
  have he : tri z f x =
      (Ici x).indicator (fun t => (x:ℂ)^(z-1)*(f t/(t:ℂ)^z)) := by
    funext t
    by_cases h : x ≤ t <;> simp [tri,h]
  rw [he, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ioi.mpr hx),
    integral_Ici_eq_integral_Ioi, integral_const_mul, smul_eq_mul]

theorem upper_mellin (hf : IntegrableOn f (Ioi 0)) (hz : 0 < z.re) :
    HasMellin (fun x => ∫ t in Ioi x, f t / (t:ℂ)^z) z
      ((∫ t in Ioi (0:ℝ), f t) / z) := by
  have h := tri_int hf hz
  have he : (fun x => ∫ t in Ioi (0:ℝ), tri z f x t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => (x:ℂ)^(z-1) • ∫ t in Ioi x, f t/(t:ℂ)^z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact tri_slice f z hx
  refine ⟨h.integral_prod_left.congr he,?_⟩
  rw [mellin, ← integral_congr_ae he, integral_integral_swap h, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun _ ht => (tri_strip f hz ht).2.1

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms tri_int
#print axioms tri_slice
#print axioms upper_mellin
