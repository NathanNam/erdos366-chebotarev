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

/-- It suffices that β is fixed strictly below one. This also
gives a concrete lower threshold depending on the gap 1−β. -/
theorem old_power_bound {β c t : ℝ} (hb : β < 1) (ht : 1 ≤ t)
    (hx : c / (1-β) ≤ √(log t)) :
    t ^ β ≤ t * exp (-(c * √(log t))) := by
  have ht0 := zero_lt_one.trans_le ht
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hb)).mp hx)
    (Real.sqrt_nonneg (log t))
  have hsq := Real.sq_sqrt (Real.log_nonneg ht)
  rw [Real.rpow_def_of_pos ht0,← Real.exp_log ht0,Real.log_exp,← Real.exp_add,
    Real.exp_le_exp]
  nlinarith only [h,hsq,congrArg (fun x : ℝ => x * β) hsq]

theorem old_power_tail {β : ℝ} (hb : β < 1) (c : ℝ) :
    ∀ᶠ t : ℝ in atTop, t ^ β ≤ t * exp (-(c * √(log t))) := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (c / (1-β)))] with t ht hx
  exact old_power_bound hb ht hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_power_bound
#print axioms Erdos366.Skeleton.Neutral.old_power_tail
