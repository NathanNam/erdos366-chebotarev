import CorrPointRef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def cappedWeight (W : ℝ → ℝ) (δ u r : ℝ) : ℝ :=
  W (min (u/r) (1/δ))

theorem capped_bound (W : ℝ → ℝ) (C : ℝ) (hm : Monotone W)
    (h0 : ∀ v, v < 1 → W v = 0) (_hC : 0 ≤ C)
    (hg : ∀ v : ℝ, 1 ≤ v → W v ≤ C*v)
    (u δ : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    IntegrableOn (cappedWeight W δ u) (Set.Ioi (0:ℝ)) ∧
      (∫ r in Set.Ioi (0:ℝ), cappedWeight W δ u r) ≤ C/δ := by
  have hm' : Measurable (cappedWeight W δ u) := by
    exact hm.measurable.comp (show Measurable (fun r : ℝ => min (u/r) (1/δ)) by fun_prop)
  have hb (r : ℝ) (hr : 0 < r) :
      ‖cappedWeight W δ u r‖ ≤ (C/δ)*unitCap 1 r := by
    unfold cappedWeight unitCap
    rw [min_self]
    by_cases h : r ≤ 1
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,h⟩),mul_one]
      have hv : 0 ≤ W (min (u/r) (1/δ)) := by
        rw [← h0 0 zero_lt_one]
        exact hm (le_min (div_pos hu hr).le (one_div_pos.mpr hd).le)
      rw [Real.norm_of_nonneg hv]
      refine (hm (min_le_right (u/r) (1/δ))).trans ?_
      simpa only [mul_one_div] using hg (1/δ) ((one_le_div hd).mpr hd')
    · rw [Set.indicator_of_notMem (fun hh => h hh.2),
        h0 _ ((min_le_left _ _).trans_lt ((div_lt_one hr).mpr (hu'.trans_lt (lt_of_not_ge h)))),
        norm_zero,mul_zero]
  have hf : IntegrableOn (fun r => (C/δ)*unitCap 1 r) (Set.Ioi (0:ℝ)) :=
    ((cap_integrable 1).const_mul (C/δ)).integrableOn
  have hB : ∀ᵐ r ∂volume.restrict (Set.Ioi (0:ℝ)), ‖cappedWeight W δ u r‖ ≤ (C/δ)*unitCap 1 r :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => hb r hr)
  refine ⟨Integrable.mono' hf hm'.aestronglyMeasurable hB,?_⟩
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le hf hB)
  rw [integral_const_mul]
  unfold unitCap
  rw [min_self,setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioi_self),setIntegral_const,smul_eq_mul,
    mul_one,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,mul_one]

theorem variation (W : ℝ → ℝ) (C : ℝ) (hm : Monotone W)
    (h0 : ∀ v, v < 1 → W v = 0) (hC : 0 ≤ C)
    (hg : ∀ v : ℝ, 1 ≤ v → W v ≤ C*v)
    (u δ : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ g r) ∧
      (∀ r : ℝ, δ ≤ r → g r = W (1/r) - W (u/r)) ∧
      (∫ r in Set.Ioi (0:ℝ), g r) ≤ (1-u)*(C/δ) := by
  obtain ⟨hi,hb⟩ := capped_bound W C hm h0 hC hg 1 δ zero_lt_one le_rfl hd hd'
  have hj := (capped_bound W C hm h0 hC hg u δ hu hu' hd hd').1
  refine ⟨fun r => cappedWeight W δ 1 r - cappedWeight W δ u r,hi.sub hj,?_,?_,?_⟩
  · intro r hr
    exact sub_nonneg.mpr (hm (min_le_min (div_le_div_of_nonneg_right hu' hr.le) le_rfl))
  · intro r hr
    have h := one_div_le_one_div_of_le hd hr
    have h' := div_le_div_of_nonneg_right hu' (hd.le.trans hr)
    simp only [cappedWeight,min_eq_left h,min_eq_left (h'.trans h)]
  · have he : cappedWeight W δ u = fun r => cappedWeight W δ 1 (r*u⁻¹) := by
      funext r
      unfold cappedWeight
      rw [← div_eq_mul_inv,one_div_div]
    rw [integral_sub hi hj,he,integral_comp_mul_right_Ioi _ _ (inv_pos.mpr hu),zero_mul,
        inv_inv,smul_eq_mul,← one_sub_mul]
    exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu')

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms cappedWeight
#print axioms capped_bound
#print axioms variation
