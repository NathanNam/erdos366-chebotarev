import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.Skeleton.Neutral
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem old_li_int {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  have h0 (u : ℝ) (h : u ∈ Set.Icc a b) : 1 < u :=
    one_lt_two.trans_le (ha.trans h.1)
  have hc : ContinuousOn (fun u : ℝ => 1 / log u) (Set.Icc a b) :=
    continuousOn_const.div
      (continuousOn_id.log (fun u h => (zero_lt_one.trans (h0 u h)).ne'))
      (fun u h => (Real.log_pos (h0 u h)).ne')
  exact hc.intervalIntegrable_of_Icc hab

/-- This includes every additive normalization, since only the derivative
above some fixed point is required. The equality holds on an entire tail. -/
theorem old_li_shift (L : ℝ → ℝ)
    (hL : ∀ᶠ t : ℝ in atTop, HasDerivAt L (1 / log t) t) :
    ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, L t = (∫ u in (2:ℝ)..t, 1 / log u) + D := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (2:ℝ)).and hL)
  have h2 := (ha a le_rfl).1
  refine ⟨L a - (∫ u in (2:ℝ)..a, 1 / log u), ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  have hh : ∀ x ∈ Set.uIcc a t, HasDerivAt L (1 / log x) x := by
    rw [Set.uIcc_of_le ht]
    exact fun x hx => (ha x hx.1).2
  have hi := old_li_int h2 ht
  rw [← intervalIntegral.integral_add_adjacent_intervals (old_li_int le_rfl h2) hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi]
  ring

theorem old_li_bound {t : ℝ} (ht : 2 ≤ t) :
    |∫ u in (2:ℝ)..t, 1 / log u| ≤ (1 / log 2) * t := by
  have h : 0 < log 2 := Real.log_pos one_lt_two
  have hn (u : ℝ) (hu : u ∈ Set.Icc 2 t) : 0 ≤ 1 / log u :=
    (one_div_pos.mpr (h.trans_le (Real.log_le_log (by norm_num) hu.1))).le
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht hn)]
  have hi : IntervalIntegrable (fun _ : ℝ => 1 / log 2) volume 2 t :=
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on ht (old_li_int le_rfl ht) hi
    (fun u hu => one_div_le_one_div_of_le h (Real.log_le_log (by norm_num) hu.1))).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_li_shift
#print axioms Erdos366.Skeleton.Neutral.old_li_bound
