import BandOscWeight
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT

variable {e g : ℝ → ℝ} {a b C K : ℝ}

/-- A dyadic piece costs at most twice the primitive bound times the growth constant
divided by the left endpoint. -/
theorem BoundedPrimitive.dyadic (h : BoundedPrimitive e C) (hg : LinearWeight g K)
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : b ≤ 2*a) :
    |∫ t in a..b, g t * (1/t^2 * e t)| ≤ 2*K*C/a := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hc := h.1
  refine (h.short hg ha hab).2.trans ?_
  calc
    K*b * (C/a^2) ≤ K*(2*a)*(C/a^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hg.1) (by positivity)
    _ = 2*K*C/a := by field_simp

/-- Summing the geometric bound is independent of the final endpoint. -/
theorem BoundedPrimitive.tail (h : BoundedPrimitive e C) (hg : LinearWeight g K)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    |∫ t in a..b, g t * (1/t^2 * e t)| ≤ 4*K*C/a := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ) < 2)
  have hna := ((div_lt_iff₀ (zero_lt_one.trans_le ha)).mp hn).le
  clear hn
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hna
    have ht : a = b := le_antisymm hab hna
    subst b
    rw [intervalIntegral.integral_same, abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg.1) h.1)
      (zero_le_one.trans ha)
  | succ n ih =>
    rcases le_total b (2*a) with hb|hb
    · have hn : 0 ≤ K*C := mul_nonneg hg.1 h.1
      exact (h.dyadic hg ha hab hb).trans
        (div_le_div_of_nonneg_right (by nlinarith) (zero_le_one.trans ha))
    have ht : a ≤ 2*a := by linarith
    have ha' := ha.trans ht
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.short hg ha ht).1
      (h.short hg ha' hb).1]
    rw [pow_succ, mul_assoc] at hna
    exact le_trans (abs_add_le _ _)
      ((add_le_add (h.dyadic hg ha ht le_rfl) (ih ha' hb hna)).trans_eq
        (by have hp := zero_lt_one.trans_le ha; field_simp; ring))

theorem BoundedPrimitive.weighted_limit (h : BoundedPrimitive e C) (hg : LinearWeight g K) :
    ∃ L : ℝ, Tendsto (fun x => ∫ t in (1:ℝ)..x, g t * (1/t^2 * e t)) atTop (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchySeq_iff'.mpr ?_)
  intro ε hε
  let a := max 1 (4*K*C/ε + 1)
  have ha : 1 ≤ a := le_max_left _ _
  have hp : 0 < a := zero_lt_one.trans_le ha
  have he : 4*K*C/a < ε := by
    rw [div_lt_iff₀ hp, mul_comm ε, ← div_lt_iff₀ hε]
    exact (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨a,fun b hb => ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (h.short hg le_rfl ha).1 (h.short hg ha hb).1, add_sub_cancel_left]
  exact (h.tail hg ha hb).trans_lt he

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms BoundedPrimitive.dyadic
#print axioms BoundedPrimitive.tail
#print axioms BoundedPrimitive.weighted_limit
