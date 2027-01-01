import PlanPsiKernel
import PlanKernel
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem psi_log_real_gamma {s e : ℂ} (hs : 0 < (s+e).re) :
    logDeriv (fun w => Gammaℝ (w + e)) s =
      (digamma ((s+e)/2) - log (Real.pi:ℂ)) / 2 := by
  have hh : 0 < ((s+e)/2).re := by rw [div_ofNat_re]; positivity
  have hgn : ∀ m : ℕ, (s+e)/2 ≠ -(m:ℂ) := by
    intro m he
    rw [he] at hh
    simp at hh
    exact (Nat.cast_nonneg m).not_gt hh
  have hf := ((hasDerivAt_id' s).add_const e).div_const 2
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd := (((hasDerivAt_id' s).add_const e).neg.div_const 2).const_cpow (Or.inl hp)
  dsimp only [Pi.neg_apply] at hd
  have hn : (Real.pi:ℂ) ^ (-(s+e)/2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hp)
  have hg : DifferentiableAt ℂ (fun w => Gamma ((w+e)/2)) s :=
    (differentiableAt_Gamma _ hgn).comp s hf.differentiableAt
  simp only [Gammaℝ_def]
  rw [logDeriv_fun_mul (f:=fun w => (Real.pi:ℂ)^(-(w+e)/2)) (g:=fun w => Gamma ((w+e)/2)) s hn (Gamma_ne_zero_of_re_pos hh) hd.differentiableAt hg,
    hf.logDeriv_Gamma hgn, logDeriv_apply,hd.deriv]
  field_simp
  ring

theorem psi_symbol (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℝ) (e : ℂ)
    (he : ∀ s, χ.gammaFactor s = Gammaℝ (s+e)) (hp : 0 < (center ξ + e).re) :
    archSymbol χ ξ =
      (Real.log q + (digamma ((center ξ+e)/2)).re - Real.log Real.pi) / 2 := by
  have h : χ.gammaFactor = fun w => Gammaℝ (w+e) := funext he
  rw [archSymbol,h,psi_log_real_gamma hp,div_ofNat_re,sub_re,log_ofReal_re,
    ← ofReal_natCast,log_ofReal_re]
  ring


#print axioms psi_log_real_gamma
#print axioms psi_symbol

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
