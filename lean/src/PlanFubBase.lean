import PlanKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Filter MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {w : ℝ → ℝ}

theorem factorAt_bound (t ξ : ℝ) : ‖factorAt t ξ‖ ≤ Real.exp (-t/2) := by
  rw [factorAt, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem reflectedAt_bound (t ξ : ℝ) : ‖reflectedAt t ξ‖ ≤ Real.exp (-t/2) := by
  rw [reflectedAt, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + Real.exp (-t))]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (Real.exp_pos _).le)).trans
    (factorAt_bound _ _)

/-- The negative part of the singular multiplier is bounded by an integrable exponential. -/
theorem directAt_lower {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    0 ≤ directAt t ξ + Real.exp (-t/2) := by
  have he : Real.exp (-t/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hf := (le_abs_self (factorAt t ξ)).trans (factorAt_bound t ξ)
  rw [directAt, div_add' _ _ _ hd.ne']
  apply div_nonneg _ hd.le
  nlinarith [mul_le_of_le_one_right (Real.exp_pos (-t)).le he]

theorem half_exp_int :
    Integrable (fun t : ℝ => Real.exp (-t/2)) (volume.restrict (Set.Ioi (0:ℝ))) := by
  rw [show (fun t : ℝ => Real.exp (-t/2)) = (fun t : ℝ => Real.exp ((-1/2)*t)) by
    funext t; congr 1; ring]
  exact integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0

theorem factor_int (hw : Integrable w) (t : ℝ) :
    Integrable (fun ξ => factorAt t ξ * w ξ) :=
  hw.bdd_mul (show Continuous (factorAt t) from by unfold factorAt; fun_prop).aestronglyMeasurable
    (Eventually.of_forall (factorAt_bound t))

theorem direct_int (hw : Integrable w) (t : ℝ) :
    Integrable (fun ξ => directAt t ξ * w ξ) := by
  simp_rw [directAt, div_mul_eq_mul_div, sub_mul]
  exact ((hw.const_mul _).sub (factor_int hw t)).div_const _

theorem reflected_int (hw : Integrable w) (t : ℝ) :
    Integrable (fun ξ => reflectedAt t ξ * w ξ) := by
  simp_rw [reflectedAt, div_mul_eq_mul_div]
  exact (factor_int hw t).div_const _

theorem direct_meas (hw : Integrable w) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => directAt z.1 z.2 * w z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have h : Measurable (fun z : ℝ × ℝ => directAt z.1 z.2) := by
    unfold directAt factorAt
    fun_prop
  exact h.aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_snd

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms factorAt_bound
#print axioms reflectedAt_bound
#print axioms directAt_lower
#print axioms half_exp_int
#print axioms factor_int
#print axioms direct_int
#print axioms reflected_int
#print axioms direct_meas
