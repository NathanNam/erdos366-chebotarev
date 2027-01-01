import AbelMeanDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped ComplexConjugate
open Complex Set

theorem center_star (t : ℝ) : conj (center t) = 1-center t := by
  simp only [center,map_add,map_mul,map_div₀,map_one,map_ofNat,conj_ofReal,conj_I]
  ring

theorem flat_mellin (K : ℂ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (clipped (fun _ => K)) (-s) (K/s) := by
  have ha : (-s-1).re < -1 := by rw [sub_re,neg_re,one_re]; linarith
  have hb : Ici (1:ℝ) ⊆ Ioi 0 := fun _ h => mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp h))
  have hc : HasMellin (Set.indicator (Ici (1:ℝ)) (fun _ : ℝ => (1:ℂ))) (-s) (1/s) := by
    simp_rw [HasMellin,mellin,MellinConvergent,← indicator_smul,IntegrableOn,
      integrable_indicator_iff measurableSet_Ici,smul_eq_mul,integral_indicator measurableSet_Ici,
      mul_one,IntegrableOn,Measure.restrict_restrict_of_subset hb]
    refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_Ioi_cpow_of_lt ha zero_lt_one),?_⟩
    rw [integral_Ici_eq_integral_Ioi,integral_Ioi_cpow_of_lt ha zero_lt_one,
      ofReal_one,one_cpow,sub_add_cancel,neg_div_neg_eq]
  have h := hasMellin_const_smul hc.1 K
  rw [hc.2,smul_eq_mul,← mul_div_assoc,mul_one] at h
  have he : clipped (fun _ => K) = fun x => K •
      (Ici (1:ℝ)).indicator (fun _ => (1:ℂ)) x := by
    funext x
    simp only [clipped,indicator_apply,mem_Ici,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [he]
  exact h

theorem conj_mellin {f : ℝ → ℂ} {z T : ℂ} (h : HasMellin f z T) :
    HasMellin (fun x => conj (f x)) (conj z) (conj T) := by
  have he : EqOn (fun u : ℝ => (u:ℂ) ^ (conj z - 1) • conj (f u))
      (fun u : ℝ => conj ((u:ℂ) ^ (z-1) • f u)) (Ioi 0) := by
    intro u hu
    have harg : (u:ℂ).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg (mem_Ioi.mp hu).le]
      exact Real.pi_pos.ne
    dsimp only
    rw [show conj z - 1 = conj (z-1) by simp, cpow_conj _ _ harg,smul_eq_mul,smul_eq_mul,
      map_mul,conj_ofReal]
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioi).mpr
      (Complex.conjLIE.integrable_comp_iff.mpr h.1)
  · rw [mellin,setIntegral_congr_fun measurableSet_Ioi he,integral_conj,← h.2]
    rfl

theorem fluct_mellin {f : ℝ → ℂ} {K : ℂ} {t : ℝ}
    (h : MellinConvergent (clipped f) (-(center t))) :
    HasMellin (fluct f K) (center t-1)
      (conj (mellin (clipped f) (-(center t))) - conj K/(1-center t)) := by
  have hK := flat_mellin K (s := center t) (by norm_num [center])
  have hh := conj_mellin (hasMellin_sub h hK.1)
  have he : fluct f K = fun x => conj (clipped f x - clipped (fun _ => K) x) := by
    funext x
    unfold fluct clipped
    split_ifs <;> simp
  rw [hK.2,map_sub,map_div₀,map_neg,center_star,neg_sub] at hh
  rw [he]
  exact hh

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms center_star
#print axioms flat_mellin
#print axioms conj_mellin
#print axioms fluct_mellin
