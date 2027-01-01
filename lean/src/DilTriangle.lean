import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Set
variable {z : ℂ} {t : ℝ}

def tri (z : ℂ) (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (Iic t).indicator (fun u : ℝ => (u:ℂ)^(z-1)*(f t/(t:ℂ)^z)) x

theorem tri_strip (f : ℝ → ℂ) (hz : 0 < z.re) (ht : 0 < t) :
    IntegrableOn (fun x => tri z f x t) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), tri z f x t) = f t/z ∧
    (∫ x in Ioi (0:ℝ), ‖tri z f x t‖) = ‖f t‖ / z.re := by
  have ha : -1 < (z-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hz' : z ≠ 0 := by intro e; simp [e] at hz
  have ht' : (t:ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast ht.ne'))
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_cpow' ha)
  unfold tri
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  refine ⟨hi.integrable.mul_const _,?_,?_⟩
  · rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioi_inter_Iic,integral_mul_const,← intervalIntegral.integral_of_le ht.le,
      integral_cpow (.inl ha),sub_add_cancel,Complex.ofReal_zero,Complex.zero_cpow hz',sub_zero]
    field_simp
  · simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioi_inter_Iic]
    have hpow : (∫ x in Ioc (0:ℝ) t, ‖(x:ℂ)^(z-1)‖) = t^z.re/z.re := by
      refine (setIntegral_congr_fun measurableSet_Ioc
        (g:=fun x : ℝ => x^(z.re-1)) (fun x hx => ?_)).trans ?_
      · simp only [Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.sub_re,Complex.one_re]
      rw [← intervalIntegral.integral_of_le ht.le,integral_rpow (.inl (by linarith)),
        sub_add_cancel,Real.zero_rpow hz.ne',sub_zero]
    simp_rw [norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos ht]
    rw [integral_mul_const,hpow]
    field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms tri
#print axioms tri_strip
