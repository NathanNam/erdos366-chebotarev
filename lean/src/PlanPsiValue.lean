import PlanPsiGamma
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem psi_factor_re (ξ t : ℝ) :
    (exp (-center ξ * t)).re = factorAt t ξ := by
  rw [exp_re, factorAt]
  have h1 : (-center ξ * t).re = -t / 2 := by
    simp [center]
    ring
  have h2 : (-center ξ * t).im = -(t*ξ) := by
    simp [center]
    ring
  rw [h1,h2,Real.cos_neg]

theorem psi_kernel_re (κ ξ t : ℝ) :
    (psiKernel (center ξ) κ t).re = symbolAt κ t ξ := by
  rw [psiKernel,← ofReal_neg,← ofReal_exp,← ofReal_one,← ofReal_sub,← ofReal_add,
    sub_re,div_ofReal_re,sub_re,ofReal_re,div_ofReal_re,mul_re,ofReal_im,
    ofReal_re,zero_mul,sub_zero,psi_factor_re,symbolAt,directAt,reflectedAt]
  ring

theorem psi_symbol_value (ξ : ℝ) {κ : ℝ} {e : ℂ}
    (hp : (e=0 ∧ (κ:ℂ)=1) ∨ (e=1 ∧ (κ:ℂ)= -1)) :
    IntegrableOn (fun t => symbolAt κ t ξ) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), symbolAt κ t ξ) =
       Real.log 2 + (digamma ((center ξ+e)/2)).re + Real.eulerMascheroniConstant := by
  have hs : 0 < (center ξ).re := by norm_num [center]
  obtain ⟨hi,he⟩ := psi_kernel_value hs hp
  simp_rw [← psi_kernel_re]
  refine ⟨hi.re,?_⟩
  have he' := integral_re hi
  rw [he] at he'
  simpa only [RCLike.re_to_complex,add_re,← ofReal_ofNat 2,log_ofReal_re,ofReal_re] using he'


#print axioms psi_factor_re
#print axioms psi_kernel_re
#print axioms psi_symbol_value

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
