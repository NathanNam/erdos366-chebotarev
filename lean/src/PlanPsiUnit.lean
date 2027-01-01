import PlanPsiBeta
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def psiUnit (z : ℂ) (x : ℝ) : ℂ := (1 - (x:ℂ)^(z-1)) / (1 - (x:ℂ))

def psiDifference (z : ℂ) (s : ℝ) (x : ℝ) : ℂ :=
  (x:ℂ)^((1:ℂ)-1) * (1-(x:ℂ))^((s:ℂ)-1) -
  (x:ℂ)^(z-1) * (1-(x:ℂ))^((s:ℂ)-1)

theorem psi_factor {x : ℝ} (hx : x < 1) (z : ℂ) (s : ℝ) :
    psiDifference z s x = psiUnit z x * (1-(x:ℂ))^(s:ℂ) := by
  have h : 1 - (x:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hx).ne'
  rw [psiDifference,psiUnit,sub_self,cpow_zero,cpow_sub _ _ h,cpow_one]
  ring

theorem psi_unit_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (psiUnit z) (Ioo (0:ℝ) 1) := by
  rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)]
  apply IntegrableOn.union
  · have hi : IntervalIntegrable (psiDifference z 0) volume 0 (1/2) :=
      (betaIntegral_convergent_left (u:=1) (by simp) (0:ℂ)).sub
        (betaIntegral_convergent_left hz 0)
    refine hi.1.congr_fun ?_ measurableSet_Ioc
    intro x hx
    simp [psi_factor (by linarith [hx.2] : x < 1)]
  · let f : ℂ → ℂ := fun w => w ^ (z-1)
    have hc : ContinuousOn (fun x : ℝ => dslope f 1 (x:ℂ)) (Icc (1/2:ℝ) 1) := by
      apply continuousOn_of_forall_continuousAt
      intro x hx
      have hf : DifferentiableAt ℂ f (x:ℂ) :=
        differentiableAt_id.cpow_const (ofReal_mem_slitPlane.mpr (by linarith [hx.1]))
      have hd : ContinuousAt (dslope f 1) (x:ℂ) := by
        by_cases he : (x:ℂ) = 1
        · rw [he] at hf ⊢
          exact continuousAt_dslope_same.mpr hf
        · exact (continuousAt_dslope_of_ne he).mpr hf.continuousAt
      exact hd.comp continuous_ofReal.continuousAt
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro x hx
    have hn : (x:ℂ) ≠ 1 := by exact_mod_cast hx.2.ne
    dsimp only
    rw [dslope_of_ne _ hn,slope_def_field,psiUnit]
    dsimp [f]
    rw [one_cpow,← neg_div_neg_eq,neg_sub,neg_sub]


#print axioms psi_factor
#print axioms psi_unit_integrable

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
