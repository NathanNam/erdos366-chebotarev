import PlanPsiGauss
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def psiExp (z : ℂ) (u : ℝ) : ℂ :=
  (exp (-(u:ℂ)) - exp (-z * u))/(1 - exp (-(u:ℂ)))

theorem psi_exp_subst (z : ℂ) (u : ℝ) :
    |(-Real.exp (-u))| • psiUnit z (Real.exp (-u)) = psiExp z u := by
  have he : (Real.exp (-u):ℂ) ^ (z - 1) = exp ((- (u:ℂ)) * (z - 1)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_neg]
  rw [abs_neg,abs_of_pos (Real.exp_pos _),psiUnit,psiExp,he,real_smul,ofReal_exp,ofReal_neg,
    ← mul_div_assoc,mul_sub,mul_one,← exp_add]
  ring_nf

theorem psi_exp_value {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (psiExp z) (Ioi (0:ℝ)) ∧
      (∫ u in Ioi (0:ℝ), psiExp z u) = digamma z + Real.eulerMascheroniConstant := by
  let f : ℝ → ℝ := fun u => Real.exp (-u)
  have him : f '' (Ioi (0:ℝ)) = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    · intro hx
      refine ⟨-Real.log x,neg_pos.mpr (Real.log_neg hx.1 hx.2),?_⟩
      simp [f,Real.exp_log hx.1]
  have hinj : InjOn f (Ioi (0:ℝ)) := by
    intro u _ v _ h
    exact neg_injective (Real.exp_injective h)
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt f (-Real.exp (-u)) (Ioi (0:ℝ)) u := by
    intro u _
    simpa only [f,Pi.neg_apply,mul_neg,mul_one] using (hasDerivAt_id' u).neg.exp.hasDerivWithinAt
      (s:=Ioi (0:ℝ))
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj
    (psiUnit z)
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj (psiUnit z)
  rw [him] at hi he
  simp only [f,psi_exp_subst] at hi he
  exact ⟨hi.mp (psi_unit_integrable hz),he.symm.trans (psi_unit_value hz)⟩


#print axioms psi_exp_subst
#print axioms psi_exp_value

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
