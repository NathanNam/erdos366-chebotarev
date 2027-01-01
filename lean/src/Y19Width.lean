import Y19Pair

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Columns
variable {s : Set ℝ}

/-- The local change of variables at Spectral 8092. -/
theorem width_dilate (hs : IsBand s) {c : ℝ} (hc : 0 < c) :
    width ((fun u => c*u) '' s) = c⁻¹ * width s := by
  unfold width
  rw [← integral_indicator ((mul_me hc).measurableSet_image' hs.measurable),
    ← logHaar_integral_mul hc,← integral_indicator hs.measurable,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have he : c*u ∈ (fun u => c*u) '' s ↔ u ∈ s :=
    (mul_me hc).injective.mem_set_image
  dsimp only
  by_cases hu : u ∈ s
  · rw [indicator_of_mem (he.mpr hu),indicator_of_mem hu,mul_inv]
  · rw [indicator_of_notMem (mt he.mp hu),indicator_of_notMem hu,mul_zero]

theorem width_eq (hs : IsBand s) :
    width s = ∫ u in s, (1:ℝ) / u^2 := by
  have hi : s ⊆ Ioi (0:ℝ) := fun _ hu => hs.pos hu
  rw [width,logHaar_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun r : ℝ => ENNReal.ofReal r⁻¹) (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs.measurable,
    Measure.restrict_restrict hs.measurable,inter_eq_self_of_subset_left hi]
  refine setIntegral_congr_fun hs.measurable ?_
  intro u hu
  dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hs.pos hu).le),smul_eq_mul,one_div,pow_two,mul_inv]

theorem width_finite (hs : IsBand s) : IntegrableOn (fun u : ℝ => (1:ℝ) / u^2) s := by
  obtain ⟨l,hl,hlo⟩ := hs.lower
  obtain ⟨r,hr⟩ := hs.upper
  have hc : ContinuousOn (fun u : ℝ => (1:ℝ) / u^2) (Icc l r) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun u hu =>
      pow_ne_zero _ (hl.trans_le hu.1).ne')
  exact (hc.integrableOn_compact isCompact_Icc).mono_set fun _ hu => ⟨hlo hu,hr hu⟩

end
end Erdos366.Bands
