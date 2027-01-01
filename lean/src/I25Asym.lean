import I25Degree
import OAI.NumberTheory.Beal.Gauss.Power
import Mathlib.Data.Nat.Choose.Bounds

namespace Erdos366.Prices.Interp

open Filter Topology OAI.NumberTheory.Beal.Gauss

set_option autoImplicit false

/-- Prices 2.5. The exact binomial overhead tends to zero for any
fixed width, number of variables and degree bound, including zero. -/
theorem error_zero (c : ℝ) (D d : ℕ) :
    Tendsto (fun n : ℕ => c / (n : ℝ) * Real.log (Nat.choose (n * D + d) d))
      atTop (𝓝 0) := by
  have hpos (n : ℕ) : 1 ≤ Nat.choose (n * D + d) d :=
    Nat.choose_pos (Nat.le_add_left d _)
  have hu := (tendsto_log_linear ((D : ℝ) + d) (by positivity)).const_mul (d : ℝ)
  rw [mul_zero] at hu
  have h : Tendsto (fun n : ℕ => Real.log (Nat.choose (n * D + d) d) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall fun n =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast hpos n)) (Nat.cast_nonneg n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hbase : n * D + d ≤ n * (D + d) + 1 := by
        rw [Nat.mul_add]
        exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left d hn) _).trans (Nat.le_succ _)
      have hpow := (Nat.choose_le_pow (n * D + d) d).trans (Nat.pow_le_pow_left hbase d)
      rw [← mul_div_assoc, ← Real.log_pow]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Real.log_le_log
      · exact_mod_cast (show 0 < Nat.choose (n * D + d) d from hpos n)
      · exact_mod_cast hpow
  simpa only [mul_zero, div_mul_eq_mul_div, mul_div_assoc] using h.const_mul c

end Erdos366.Prices.Interp
