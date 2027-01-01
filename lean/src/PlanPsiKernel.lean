import PlanPsiExp
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def psiKernel (s κ : ℂ) (u : ℝ) : ℂ :=
  (exp (-(u:ℂ)) - exp (-s * u))/(1 - exp (-(u:ℂ))) -
    κ * exp (-s * u)/(1+exp (-(u:ℂ)))

theorem psi_kernel_scale (s e κ : ℂ) (hp : (e=0 ∧ κ=1) ∨ (e=1 ∧ κ= -1))
    {u : ℝ} (hu : 0 < u) :
    psiKernel s κ u =
      2 * psiExp ((s+e)/2) (2*u) - psiExp (1/2) (2*u) := by
  have h0 : (exp (-(u:ℂ))) ≠ 1 := by
    rw [← ofReal_neg,← ofReal_exp]
    exact_mod_cast (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).ne
  have h1 : 1 + exp (-(u:ℂ)) ≠ 0 := by
    rw [← ofReal_neg,← ofReal_exp]
    exact_mod_cast (show (1:ℝ) + Real.exp (-u) ≠ 0 by positivity)
  have hm : 1 - exp (-(u:ℂ)) ≠ 0 := sub_ne_zero.mpr h0.symm
  unfold psiKernel psiExp
  rw [ofReal_mul,ofReal_ofNat,show -(2*(u:ℂ)) = -(u:ℂ) + -u by ring, exp_add,
    show -((1:ℂ)/2) * (2*(u:ℂ)) = -(u:ℂ) by ring]
  rw [show 1 - exp (-(u:ℂ)) * exp (-(u:ℂ)) = (1-exp (-(u:ℂ))) * (1+exp (-(u:ℂ))) by ring]
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show -((s+0)/2) * (2*(u:ℂ)) = -s*u by ring]
    field_simp
    ring
  · rw [show -((s+1)/2) * (2*(u:ℂ)) = -s*u + -u by ring,exp_add]
    field_simp
    ring

theorem psi_exp_value_double {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u => psiExp z (2*u)) (Ioi (0:ℝ)) ∧
      (∫ u in Ioi (0:ℝ), psiExp z (2*u)) = (digamma z + Real.eulerMascheroniConstant)/2 := by
  obtain ⟨hi,he⟩ := psi_exp_value hz
  constructor
  · rw [integrableOn_Ioi_comp_mul_left_iff _ 0 (by norm_num : (0:ℝ)<2),mul_zero]
    exact hi
  · rw [integral_comp_mul_left_Ioi _ 0 (by norm_num : (0:ℝ)<2),mul_zero,he,real_smul,
      ofReal_inv,ofReal_ofNat]
    ring

theorem psi_kernel_value {s e κ : ℂ} (hs : 0 < s.re)
    (hp : (e=0 ∧ κ=1) ∨ (e=1 ∧ κ= -1)) :
    IntegrableOn (psiKernel s κ) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), psiKernel s κ u) =
       log 2 + digamma ((s+e)/2) + Real.eulerMascheroniConstant := by
  have h : 0 < ((s+e)/2).re := by
    rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> linarith
  obtain ⟨hi,he⟩ := psi_exp_value_double h
  obtain ⟨hi',he'⟩ := psi_exp_value_double (z:=1/2) (by norm_num)
  have eq := fun u (hu : u ∈ Ioi (0:ℝ)) => psi_kernel_scale s e κ hp hu
  constructor
  · exact (integrableOn_congr_fun eq measurableSet_Ioi).mpr ((hi.const_mul 2).sub hi')
  · rw [setIntegral_congr_fun measurableSet_Ioi eq,
      integral_sub (hi.const_mul 2) hi',integral_const_mul,he,he',digamma_one_half]
    ring


#print axioms psi_kernel_scale
#print axioms psi_exp_value_double
#print axioms psi_kernel_value

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
