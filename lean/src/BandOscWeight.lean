import PulsePNTOscillation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT

/-- The centered function is integrable on finite intervals and has a bounded primitive. -/
def BoundedPrimitive (e : ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable e volume a b) ∧
  (∀ a b : ℝ, 1 ≤ a → a ≤ b → |∫ t in a..b, e t| ≤ C)

variable {e g : ℝ → ℝ} {a b C K : ℝ}

/-- Apply the second mean-value theorem with the decreasing factor. -/
theorem BoundedPrimitive.invSq (h : BoundedPrimitive e C) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (1/t^2) * e t) volume a b ∧
      |∫ t in a..b, (1/t^2) * e t| ≤ C/a^2 := by
  have hi := h.2.1 a b ha hab
  have hp : 0 < a := zero_lt_one.trans_le ha
  constructor
  · refine hi.continuousOn_mul ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (hp.trans_le ht.1).ne')
  have hw : AntitoneOn (fun t : ℝ => 1/t^2) (Icc a b) := by
    intro x hx y hy hxy
    exact one_div_le_one_div_of_le (sq_pos_of_pos (hp.trans_le hx.1))
      (pow_le_pow_left₀ (hp.le.trans hx.1) hxy 2)
  obtain ⟨c,hc,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hab
    (show 0 ≤ 1/b^2 by positivity) hw hi
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 1/a^2 by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (h.2.2 a c ha hc.1)
    (by positivity : 0 ≤ 1/a^2)) (by rw [one_div,inv_mul_eq_div])

/-- A monotone multiplier with linear growth. -/
def LinearWeight (g : ℝ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ Monotone g ∧ ∀ t : ℝ, 1 ≤ t → 0 ≤ g t ∧ g t ≤ K*t

theorem BoundedPrimitive.short (h : BoundedPrimitive e C) (hg : LinearWeight g K)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => g t * (1/t^2 * e t)) volume a b ∧
      |∫ t in a..b, g t * (1/t^2 * e t)| ≤ K*b * (C/a^2) := by
  have hi := (h.invSq ha hab).1
  have hga := (hg.2.2 a ha).1
  obtain ⟨hgb,hkb⟩ := hg.2.2 b (ha.trans hab)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hab] at hi ⊢
    refine Integrable.bdd_mul hi hg.2.1.measurable.aestronglyMeasurable (c:=g b) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hga.trans (hg.2.1 ht.1))]
    exact hg.2.1 ht.2.le
  obtain ⟨c,hc,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab
    hga (hg.2.1.monotoneOn _) hi
  rw [he,abs_mul,abs_of_nonneg hgb]
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hc' : C/c^2 ≤ C/a^2 :=
    div_le_div_of_nonneg_left h.1 (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hc.1 2)
  exact mul_le_mul hkb ((h.invSq (ha.trans hc.1) hc.2).2.trans hc') (abs_nonneg _)
    (hgb.trans hkb)

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms BoundedPrimitive.invSq
#print axioms BoundedPrimitive.short
