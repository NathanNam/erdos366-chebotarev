import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos366.Skeleton.Neutral
open Real Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Uniform in t ≥ x. The quadratic inequality costs only the fixed
factor exp(c²/2), so arbitrary choices of the right endpoint are safe. -/
theorem old_endpoint_decay (c : ℝ) (_hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ x t : ℝ, 2 ≤ x → x ≤ t →
      Real.log t / t ≤ D * Real.exp (-c * Real.sqrt (Real.log x)) := by
  refine ⟨2 * exp (c^2/2), by positivity, ?_⟩
  intro x t hx hxt
  have hx1 : 1 < x := one_lt_two.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have ht := hx0.trans_le hxt
  have hsq := Real.sq_sqrt (Real.log_pos hx1).le
  have hlg := Real.log_le_log hx0 hxt
  have hu : log t ≤ 2 * exp (log t / 2) := by
    linarith only [Real.add_one_le_exp (log t / 2)]
  calc
    _ ≤ 2 * exp (log t / 2) / exp (log t) := by
      rw [Real.exp_log ht]
      exact div_le_div_of_nonneg_right hu ht.le
    _ = 2 * exp (log t / 2 - log t) := by rw [Real.exp_sub,mul_div_assoc]
    _ ≤ 2 * exp (c^2/2 + -c * √(log x)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith only [hsq,hlg,sq_nonneg (c - √(log x))]
    _ = _ := by rw [Real.exp_add,mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_endpoint_decay
