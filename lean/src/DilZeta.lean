import DilBase
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The normalized principal logarithmic derivative, with the value of the
removable singularity supplied explicitly. -/
def zetaFactor (s : ℂ) : ℂ := if s = 1 then 1 else (s-1) * (-logDeriv riemannZeta s)

theorem zetaFactor_one : zetaFactor 1 = 1 := by simp [zetaFactor]

theorem zetaFactor_off {s : ℂ} (hs : s ≠ 1) :
    zetaFactor s = (s-1) * (-logDeriv riemannZeta s) := by simp [zetaFactor,hs]

theorem zetaFactor_local :
    zetaFactor =ᶠ[𝓝 1] (fun s : ℂ => 1 - (s-1) * logDeriv riemannZeta₁ s) := by
  filter_upwards [riemannZeta₁_ne_zero_of_near_one] with s hn
  rcases eq_or_ne s 1 with rfl|hs
  · simp [zetaFactor_one]
  · have h₁ := sub_ne_zero.mpr hs
    rw [zetaFactor_off hs,logDeriv_apply,logDeriv_apply,
      deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs,riemannZeta_eq_inv_sub_mul hs]
    field_simp
    ring

theorem zeta_regular_log : _root_.AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := by
  have h := differentiable_riemannZeta₁.analyticAt 1
  exact h.deriv.div h (by simp)

theorem zetaFactor_analytic : _root_.AnalyticAt ℂ zetaFactor 1 := by
  apply _root_.AnalyticAt.congr _ zetaFactor_local.symm
  exact analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul zeta_regular_log)

theorem zetaFactor_deriv :
    HasDerivAt zetaFactor (-(Real.eulerMascheroniConstant:ℂ)) 1 := by
  apply HasDerivAt.congr_of_eventuallyEq _ zetaFactor_local
  have h := (((hasDerivAt_id' (1:ℂ)).sub_const 1).mul
    zeta_regular_log.differentiableAt.hasDerivAt).const_sub 1
  simpa only [Pi.mul_apply,sub_self,one_mul,zero_mul,add_zero,logDeriv_apply,riemannZeta₁_one,div_one,
    deriv_riemannZeta₁_one] using h

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms zetaFactor
#print axioms zetaFactor_one
#print axioms zetaFactor_off
#print axioms zetaFactor_local
#print axioms zeta_regular_log
#print axioms zetaFactor_analytic
#print axioms zetaFactor_deriv
