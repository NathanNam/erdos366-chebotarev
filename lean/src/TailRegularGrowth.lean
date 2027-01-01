import TailRegularBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Asymptotics

theorem logarithmic_regular {f : ℝ → ℂ} (hm : Measurable f) (hz : ∀ x < 1, f x = 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * (3 * Real.log x + 3))
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent f (-s) ∧ DifferentiableAt ℂ (mellin f) (-s) := by
  have hl : LocallyIntegrableOn f (Set.Ioi 0) := by
    have hct : Continuous (fun x : ℝ => C * (3*x)) := by fun_prop
    apply (hct.locallyIntegrable.locallyIntegrableOn _).mono hm.aestronglyMeasurable
    filter_upwards with x
    rcases lt_or_ge x 1 with hx|hx
    · rw [hz x hx, norm_zero]
      exact norm_nonneg _
    · refine (hb x hx).trans ?_
      rw [Real.norm_eq_abs]
      have hx' := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hc) (le_abs_self _)
  have hbot : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-((-s).re-1))) := by
    apply IsBigO.of_bound'
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
    rw [hz x hx, norm_zero]
    exact norm_nonneg _
  have htop : f =O[atTop] (fun x : ℝ => x ^ (-(-(s.re/2)))) := by
    have he : 0 < s.re/2 := by linarith
    apply IsBigO.of_bound (C*6)
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ)<1)] with x hx hx'
    simp only [Real.norm_eq_abs,one_mul] at hx'
    rw [neg_neg,Real.norm_eq_abs,mul_assoc]
    refine (hb x hx).trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith [le_abs_self (Real.log x),Real.one_le_rpow hx he.le,le_abs_self (x^(s.re/2))]
  have hsq : (-s).re < -(s.re/2) := by rw [Complex.neg_re]; linarith
  exact ⟨mellinConvergent_of_isBigO_rpow hl htop hsq hbot (by linarith),
    mellin_differentiableAt_of_isBigO_rpow hl htop hsq hbot (by linarith)⟩

variable {M : ℕ}

theorem coeff_regular (χ : DirichletCharacter ℂ M) (X : ℝ → ℕ → ℝ)
    (hm : ∀ b ∈ Ico 1 M, Measurable (fun v => X v b))
    (hb : ∀ v : ℝ, 1 ≤ v → ∀ b ∈ Ico 1 M, |X v b| ≤ 3 * Real.log v + 3)
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (clipped (fun v => coeff χ (X v))) (-s) ∧
    DifferentiableAt ℂ (mellin (clipped (fun v => coeff χ (X v)))) (-s) := by
  let C := ∑ b ∈ Ico 1 M, ‖χ (b : ZMod M)‖
  have hc : 0 ≤ C / ‖(M:ℂ)-1‖ := div_nonneg
    (sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  refine logarithmic_regular ?_ (fun x hx => by simp [clipped,hx.not_ge]) hc ?_ hs
  · have hw : Measurable (fun v => coeff χ (X v)) := by
      unfold coeff
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro b hn
      exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hm b hn))
    exact hw.ite measurableSet_Ici measurable_const
  · intro x hx
    simp only [clipped, hx, ↓reduceIte, coeff, norm_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    unfold C
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro b hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x hx b hn) (norm_nonneg _)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms logarithmic_regular
#print axioms coeff_regular
