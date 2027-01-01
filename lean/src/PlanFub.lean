import PlanFubBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Filter MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {w p q : ℝ → ℝ}

/-- Add an integrable exponential to make the product nonnegative.
Its iterated norm integral is then the known mean plus a finite correction. -/
theorem self_kernel (hw : Integrable w) (hp : ∀ ξ, 0 ≤ w ξ)
    (hd : IntegrableOn (directMean w) (Set.Ioi 0)) : summableKernel w := by
  let F := fun z : ℝ × ℝ => directAt z.1 z.2 * w z.2
  let G := fun z : ℝ × ℝ => Real.exp (-z.1/2) * w z.2
  have hg : Integrable G ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
    half_exp_int.mul_prod hw
  have hfg : Integrable (F + G) ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) := by
    apply (integrable_prod_iff ((direct_meas hw).add hg.aestronglyMeasurable)).mpr
    constructor
    · filter_upwards with t
      exact (direct_int hw t).add (hw.const_mul (Real.exp (-t/2)))
    · refine (hd.add (half_exp_int.mul_const (∫ ξ, w ξ))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hs (ξ : ℝ) : 0 ≤ (F+G) (t, ξ) := by
        change 0 ≤ directAt t ξ * w ξ + Real.exp (-t/2) * w ξ
        rw [← add_mul]
        exact mul_nonneg (directAt_lower ht ξ) (hp ξ)
      change directMean w t + Real.exp (-t/2) * (∫ ξ, w ξ) =
        ∫ ξ, ‖(F+G) (t,ξ)‖
      simp_rw [Real.norm_of_nonneg (hs _), Pi.add_apply]
      dsimp only [F,G,directMean]
      rw [integral_add (direct_int hw t) (hw.const_mul _), integral_const_mul]
  unfold summableKernel
  exact show Integrable F _ from (add_sub_cancel_right F G) ▸ hfg.sub hg

/-- A pointwise bound by two diagonal weights suffices for the mixed term. -/
theorem cross_kernel (hw : Integrable w) (hp : summableKernel p) (hq : summableKernel q)
    (h : ∀ ξ, |w ξ| ≤ |p ξ| + |q ξ|) : summableKernel w := by
  unfold summableKernel at hp hq ⊢
  apply (hp.norm.add hq.norm).mono' (direct_meas hw)
  filter_upwards with z
  change ‖directAt z.1 z.2 * w z.2‖ ≤
    ‖directAt z.1 z.2 * p z.2‖ + ‖directAt z.1 z.2 * q z.2‖
  rw [norm_mul, norm_mul, norm_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h z.2) (norm_nonneg _)

/-- The reflected term admits an absolute product majorant for every integrable weight. -/
theorem reflected_kernel (hw : Integrable w) :
    Integrable (fun z : ℝ × ℝ => reflectedAt z.1 z.2 * w z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have h : Measurable (fun z : ℝ × ℝ => reflectedAt z.1 z.2) := by
    unfold reflectedAt factorAt
    fun_prop
  apply (half_exp_int.mul_prod hw.norm).mono'
    (h.aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_snd)
  filter_upwards with z
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (reflectedAt_bound _ _) (norm_nonneg _)

theorem symbol_kernel (hw : Integrable w) (hd : summableKernel w) (κ : ℝ) :
    Integrable (fun z : ℝ × ℝ => symbolAt κ z.1 z.2 * w z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  unfold summableKernel at hd
  refine (hd.sub ((reflected_kernel hw).const_mul κ)).congr ?_
  filter_upwards with z
  rw [Pi.sub_apply, symbolAt, sub_mul, mul_assoc]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms self_kernel
#print axioms cross_kernel
#print axioms reflected_kernel
#print axioms symbol_kernel
