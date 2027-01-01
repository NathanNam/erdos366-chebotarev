import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.DSlope
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
/-- Approach the second argument of the beta integral from the right. -/
theorem psi_beta_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun s : ℝ => (1:ℂ) / (s:ℂ) - betaIntegral z (s:ℂ)) (𝓝[>] 0)
      (𝓝 (digamma z + Real.eulerMascheroniConstant)) := by
  have hdz := (differentiableAt_Gamma z (by
    rintro m rfl
    simp at hz
    exact (Nat.cast_nonneg m).not_gt hz)).hasDerivAt
  have hgn := Gamma_ne_zero_of_re_pos hz
  have hs : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_zero] using
        (continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact ofReal_ne_zero.mpr hs.ne'
  have ht := hdz.tendsto_slope_zero.comp hs
  have hu := hasDerivAt_Gamma_one.tendsto_slope_zero.comp hs
  have hv : Tendsto (fun s : ℝ => Gamma (z + s)) (𝓝[>] 0) (𝓝 (Gamma z)) := by
    apply hdz.continuousAt.tendsto.comp
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := z)).add (hs.mono_right nhdsWithin_le_nhds))
  have hh := (ht.sub (hu.const_mul (Gamma z))).div hv hgn
  rw [show (deriv Gamma z - Gamma z * - (Real.eulerMascheroniConstant:ℂ))/Gamma z =
       digamma z + Real.eulerMascheroniConstant by
         rw [digamma_def,logDeriv_apply]; field_simp; ring] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
  dsimp only [Function.comp_apply,smul_eq_mul,Pi.div_apply]
  have hs' : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
  have hgn' : Gamma (z + s) ≠ 0 := Gamma_ne_zero_of_re_pos (add_pos hz hs0)
  rw [betaIntegral_eq_Gamma_mul_div _ _ hz hs0, Gamma_one, add_comm 1, Gamma_add_one _ hs']
  field_simp
  ring


#print axioms psi_beta_limit

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
