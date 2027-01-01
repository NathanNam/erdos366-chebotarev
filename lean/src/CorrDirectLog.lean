import CorrBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def logReg (p : ℝ → ℝ) (t : ℝ) :=
  (Real.exp (-t)*p 1 - p (Real.exp (-t)))/(1-Real.exp (-t))

def logRef (p : ℝ → ℝ) (t : ℝ) :=
  p (Real.exp (-t))/(1+Real.exp (-t))

theorem decay_image :
    (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
  · intro hy
    exact ⟨-Real.log y,neg_pos.mpr (Real.log_neg hy.1 hy.2),by simp only [neg_neg,Real.exp_log hy.1]⟩

theorem decay_subst (g f : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 1)
    (he : ∀ t : ℝ, Real.exp (-t) * g (Real.exp (-t)) = f t) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t) = ∫ u in (0:ℝ)..1, g u := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt
      (fun s => Real.exp (-s)) (-Real.exp (-t)) (Ioi 0) t := by
    intro t _
    simpa only [Pi.neg_apply, mul_neg, mul_one] using! (hasDerivAt_id' t).neg.exp.hasDerivWithinAt
      (s := Ioi 0)
  have hi : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    intro t ht s hs h
    exact neg_injective (Real.exp_injective h)
  have eq : (fun t : ℝ => |-Real.exp (-t)| • g (Real.exp (-t))) = f := by
    funext t
    rw [abs_neg,abs_of_pos (Real.exp_pos _),smul_eq_mul,he]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo, ← decay_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi,eq] at hg
  refine ⟨hg,?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← decay_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi,eq]

theorem reg_log (p : ℝ → ℝ) (h : IntervalIntegrable (reg p) volume 0 1) :
    IntegrableOn (logReg p) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), logReg p t) = ∫ u in (0:ℝ)..1, reg p u := by
  apply decay_subst _ _ h
  intro t
  unfold reg logReg
  rw [← mul_div_assoc,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem ref_log (p : ℝ → ℝ) (h : IntervalIntegrable (refK p) volume 0 1) :
    IntegrableOn (logRef p) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), logRef p t) = ∫ u in (0:ℝ)..1, refK p u := by
  apply decay_subst _ _ h
  intro t
  unfold refK logRef
  rw [← mul_div_assoc,mul_div_mul_left _ _ (Real.exp_pos _).ne']

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms decay_image
#print axioms decay_subst
#print axioms reg_log
#print axioms ref_log
