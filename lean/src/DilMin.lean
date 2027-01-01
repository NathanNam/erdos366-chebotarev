import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Set Complex
variable {z : ℂ}

theorem min_mellin (hl : 1 < z.re) (hu : z.re < 2) :
    HasMellin (fun x : ℝ => ((min x 1 : ℝ):ℂ)) (z-2) (1/((z-1)*(2-z))) := by
  have ha : (z-2-1).re < -1 := by norm_num; linarith
  have hb : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hc : HasMellin (Set.indicator (Ioi (1:ℝ)) (fun _ : ℝ => (1:ℂ))) (z-2) (1/(2-z)) := by
    simp_rw [HasMellin, mellin, MellinConvergent, ← indicator_smul, IntegrableOn,
      integrable_indicator_iff measurableSet_Ioi, smul_eq_mul, integral_indicator measurableSet_Ioi,
      mul_one, IntegrableOn, Measure.restrict_restrict_of_subset hb]
    refine ⟨integrableOn_Ioi_cpow_of_lt ha zero_lt_one,?_⟩
    rw [integral_Ioi_cpow_of_lt ha zero_lt_one,ofReal_one,one_cpow,sub_add_cancel,
      show z-2 = -(2-z) by ring,neg_div_neg_eq]
  have hh := hasMellin_cpow_Ioc 1 (s := z-2) (by norm_num; linarith)
  simp only [cpow_one,show z-2+1 = z-1 by ring] at hh
  have H := hasMellin_add hh.1 hc.1
  rw [hh.2,hc.2] at H
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)) x +
      (Ioi (1:ℝ)).indicator (fun _ => (1:ℂ)) x = ((min x 1 : ℝ):ℂ) := by
    rcases le_or_gt x 1 with h|h
    · simp [Set.mem_Ioi.mp hx,h.not_gt,h]
    · simp [h,h.not_ge,min_eq_right h.le]
  have h1 : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hl)
  have h2 : 2-z ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at hu)
  have hh' : 1/(z-1)+1/(2-z) = 1/((z-1)*(2-z)) := by field_simp; ring
  rw [← hh']
  refine ⟨H.1.congr_fun ?_ measurableSet_Ioi,Eq.trans ?_ H.2⟩
  · intro x hx
    exact congrArg ((x:ℂ)^(z-2-1) • ·) (he x hx)
  · exact setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => congrArg ((x:ℂ)^(z-2-1) • ·) (he x hx).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms min_mellin
