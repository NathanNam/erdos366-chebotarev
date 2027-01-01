import V57LogError
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A sufficient radius threshold independent of the approximating function. -/
theorem radius_threshold {u B : ℝ} (hu : 0 < u) (hB : 0 ≤ B) {M : ℝ} {d : ℂ}
    (hM : -Real.log (u / (u + (B + 1))) ≤ M) (hd : ‖d‖ ≤ Real.exp (-M)) :
    ‖d‖ * (u + (B + 1)) ≤ u := by
  have ha : 0 < u + (B + 1) := by linarith
  apply (le_div_iff₀ ha).mp
  have hn : -M ≤ Real.log (u / (u + (B + 1))) := by linarith
  exact (hd.trans (Real.exp_le_exp.mpr hn)).trans_eq (Real.exp_log (div_pos hu ha))

/-- Spectral 4324–4337. Both the approximation tolerance and the lower
threshold on M are chosen before P, the point and the argument of d. -/
theorem log_control {X : Type} [TopologicalSpace X] {D : Set X} (hD : IsCompact D)
    {f : X → ℂ} (hf : ContinuousOn f D) {η : ℝ} (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∃ R : ℝ, ∀ P : X → ℂ,
      (∀ x ∈ D, ‖P x - (Complex.exp (-(f x) / 2) - 1)‖ < u) →
      ∀ M : ℝ, R ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) → ∀ x ∈ D,
        1 + (1-d)*P x ≠ 0 ∧ |Real.log ‖1+(1-d)*P x‖ + (f x).re/2| < η := by
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn hf
  let B := Real.exp (A/2)
  let u := logMargin η * Real.exp (-A/2) / 2
  have hu : 0 < u := half_pos (mul_pos (logMargin_pos hη) (Real.exp_pos _))
  refine ⟨u,hu,-Real.log (u / (u + (B + 1))),?_⟩
  intro P hP M hM d hd x hx
  have hab := abs_le.mp ((Complex.abs_re_le_norm _).trans (hA x hx))
  have hflo : Real.exp (-A/2) ≤ ‖Complex.exp (-(f x)/2)‖ := by
    rw [Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re,Real.exp_le_exp]
    linarith [hab.2]
  have hfhi : ‖Complex.exp (-(f x)/2)‖ ≤ B := by
    rw [Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith [hab.1])
  have hsmall := radius_threshold hu (Real.exp_pos (A/2)).le hM hd
  have hu' : u + u ≤ logMargin η * ‖Complex.exp (-(f x)/2)‖ := by
    rw [show u + u = logMargin η * Real.exp (-A/2) from add_halves _]
    exact mul_le_mul_of_nonneg_left hflo (logMargin_pos hη).le
  have he := log_relative ((multiplier_error (hP x hx) hfhi hsmall).trans_le hu')
  rw [Complex.div_ofNat_re,Complex.neg_re,neg_div,sub_neg_eq_add] at he
  exact he

end
end Erdos366.Phase
