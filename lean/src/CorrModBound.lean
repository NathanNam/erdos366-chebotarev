import CorrMod

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def guardReg (C t : ℝ) : ℝ :=
  Real.exp (-t) * (1 + C * (Real.sqrt (1-Real.exp (-t)))⁻¹)

theorem guard_integrable (C : ℝ) : IntegrableOn (guardReg C) (Set.Ioi 0) := by
  have hs : IntervalIntegrable (fun t : ℝ => (Real.sqrt t)⁻¹) volume 0 1 := by
    apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2:ℝ))).congr_uIoo
    intro t ht
    rw [Set.uIoo_of_le zero_le_one] at ht
    dsimp only
    rw [Real.sqrt_eq_rpow,Real.rpow_neg ht.1.le]
  have ht : IntervalIntegrable (fun u : ℝ => (Real.sqrt (1-u))⁻¹) volume 0 1 := by
    simpa only [sub_zero,sub_self] using hs.symm.comp_sub_left 1
  have hi : IntervalIntegrable (fun u : ℝ => 1 + C * (Real.sqrt (1-u))⁻¹) volume 0 1 :=
    intervalIntegrable_const.add (ht.const_mul C)
  exact (decay_subst _ (guardReg C) hi (fun _ => rfl)).1

theorem guard_algebra {C u x y : ℝ} (hu : 0 < u) (h1 : u < 1)
    (h : |y-x| ≤ C * Real.sqrt (1-u)) (hs : |y| ≤ u) :
    |(u*x - y)/(1-u)| ≤ u * (1 + C * (Real.sqrt (1-u))⁻¹) := by
  have hp := sub_pos.mpr h1
  have hq := Real.sqrt_pos.mpr hp
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,show u*x-y = u*(x-y)-(1-u)*y by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos hp,abs_sub_comm x y]
  refine (add_le_add (mul_le_mul_of_nonneg_left h hu.le)
    (mul_le_mul_of_nonneg_left hs hp.le)).trans_eq ?_
  have he : (Real.sqrt (1-u))⁻¹ * (1-u) = Real.sqrt (1-u) := by
    have hh := Real.sq_sqrt hp.le
    field_simp
    linarith
  linear_combination -u*C*he

theorem reg_bound {X Y : Profile ℕ} {a b : ℕ} {C : ℝ}
    (hx : SmallAt X a) (hy : SmallAt Y b)
    (hm : ∀ u : ℝ, 0 < u → u ≤ 1 →
      |physical X Y a b u - physical X Y a b 1| ≤ C * Real.sqrt (1-u))
    (t : ℝ) (ht : 0 < t) : ‖logReg (physical X Y a b) t‖ ≤ guardReg C t := by
  have hu := Real.exp_pos (-t)
  have h1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  rw [Real.norm_eq_abs]
  exact guard_algebra hu h1 (hm _ hu h1.le)
    ((Real.norm_eq_abs _).symm.le.trans ((physical_cap hx hy hu).trans (min_le_right _ _)))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms guard_integrable
#print axioms guard_algebra
#print axioms reg_bound
