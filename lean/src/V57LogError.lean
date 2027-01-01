import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A strict relative error below this threshold keeps the multiplier
nonzero and gives both sides of the logarithmic approximation. -/
def logMargin (η : ℝ) : ℝ := min (1 - Real.exp (-η)) (Real.exp η - 1)

theorem logMargin_pos {η : ℝ} (hη : 0 < η) : 0 < logMargin η := by
  have h₁ := Real.exp_lt_exp.mpr (neg_neg_of_pos hη)
  have h₂ := Real.exp_lt_exp.mpr hη
  rw [Real.exp_zero] at h₁ h₂
  exact lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)

theorem log_relative {η : ℝ} {y z : ℂ}
    (hy : ‖y - Complex.exp z‖ < logMargin η * ‖Complex.exp z‖) :
    y ≠ 0 ∧ |Real.log ‖y‖ - z.re| < η := by
  have h := (abs_norm_sub_norm_le y (Complex.exp z)).trans_lt hy
  rw [Complex.norm_exp] at h
  have h₁ := (abs_lt.mp h).1
  have h₂ := (abs_lt.mp h).2
  have hlo : Real.exp (-η + z.re) < ‖y‖ := by
    rw [Real.exp_add]
    have hm := mul_le_mul_of_nonneg_right
      (show logMargin η ≤ 1 - Real.exp (-η) from min_le_left _ _)
      (Real.exp_pos z.re).le
    linarith
  have hhi : ‖y‖ < Real.exp (η + z.re) := by
    rw [Real.exp_add]
    have hm := mul_le_mul_of_nonneg_right
      (show logMargin η ≤ Real.exp η - 1 from min_le_right _ _)
      (Real.exp_pos z.re).le
    linarith
  have hp := (Real.exp_pos _).trans hlo
  have hl := Real.log_lt_log (Real.exp_pos _) hlo
  have hr := Real.log_lt_log hp hhi
  rw [Real.log_exp] at hl hr
  exact ⟨norm_pos_iff.mp hp, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem multiplier_error {d P F : ℂ} {u B : ℝ} (hp : ‖P - (F - 1)‖ < u)
    (hf : ‖F‖ ≤ B) (hd : ‖d‖ * (u + (B + 1)) ≤ u) :
    ‖1 + (1-d)*P - F‖ < u + u := by
  have h := norm_sub_le F 1
  rw [norm_one] at h
  have hP : ‖P‖ ≤ u + (B + 1) :=
    (norm_le_norm_sub_add P (F - 1)).trans (add_le_add hp.le
      (h.trans (add_le_add_left hf 1)))
  have hmul : ‖d*P‖ ≤ u := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans hd
  rw [show 1 + (1-d)*P - F = (P - (F - 1)) - d*P by ring]
  exact (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le hp hmul)

end
end Erdos366.Phase
