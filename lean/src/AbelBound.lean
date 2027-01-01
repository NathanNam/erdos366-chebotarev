import AbelPrimitive
import AbelTemper

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {p : ℝ → ℂ}

theorem upper_tempered (hz : ∀ x : ℝ, x < 1 → p x = 0)
    (hi : ∀ z : ℂ, z.re < 2 → MellinConvergent p (z-2)) :
    tempered (fun z : ℂ => mellin p (z-2)) := by
  let w : ℂ := 3/2
  have hw : w.re = 3/2 := by norm_num [w]
  let F (z : ℂ) (v : ℝ) := (v:ℂ)^(z-2-1) • p v
  apply tempered_bound (C:=∫ v in Set.Ioi 0, ‖F w v‖)
  intro z _ hb _
  refine (norm_integral_le_integral_norm (μ:=volume.restrict (Set.Ioi (0:ℝ)))
    (F z)).trans ?_
  apply integral_mono_ae (hi z (by linarith)).integrable.norm (hi w (by linarith)).integrable.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rcases lt_or_ge x 1 with h|h
  · simp [hz _ h]
  · simp only [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hx)]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h ?_) (norm_nonneg _)
    simp only [Complex.sub_re]
    linarith

theorem temp_inverse : tempered (fun z : ℂ => z⁻¹) := by
  apply tempered_bound (C:=1)
  intro z _ _ ht
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (ht.trans (Complex.abs_im_le_norm z))

theorem reg_part_good {f : ℝ → ℂ} {K : ℂ} (h : MeansTo f K) :
    DifferentiableOn ℂ (regPart f K) strip ∧ tempered (regPart f K) := by
  constructor
  · intro z hz
    have hm := (h.regular (show z.re < 2 by linarith [hz.2])).2
    exact ((differentiableAt_const (2:ℂ) |>.sub differentiableAt_id).mul
      (hm.comp z (differentiableAt_id.sub_const (2:ℂ)))).differentiableWithinAt
  · exact ((tempered_const 2).sub tempered_id).mul (upper_tempered
      (fun _ hx => (fluct_low _ _ hx.le).2) (fun _ hz => (h.regular hz).1))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms upper_tempered
#print axioms temp_inverse
#print axioms reg_part_good
