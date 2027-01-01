import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Real

/-- Spectral 4059–4063, including its stated value at zero. -/
def penalty (C t : ℝ) : ℝ := max (t * (C + (log t - 1) / 2)) 0

theorem penalty_zero (C : ℝ) : penalty C 0 = 0 := by
  simp [penalty]

theorem log_ratio_step {x : ℝ} (hx : 0 < x) :
    1 ≤ (x + 1/2) * (log (x + 1) - log x) := by
  have h := le_log_one_add_of_nonneg (inv_nonneg.mpr hx.le)
  rw [show 1 + x⁻¹ = (x + 1)/x by field_simp, log_div (by positivity) hx.ne'] at h
  calc
    1 = (x + 1/2) * (2 * x⁻¹ / (x⁻¹ + 2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The elementary bound k! ≤ e √k (k/e)^k for positive k. -/
theorem log_factorial_bound (k : ℕ) (hk : 1 ≤ k) :
    log (k.factorial : ℝ) ≤ (k + 1/2 : ℝ) * log k - k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) hf.ne']
    linarith [log_ratio_step h]

/-- Spectral 4149–4153. The positive part of the penalty handles every C. -/
theorem penalty_log (C : ℝ) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    k * (C - log b / 2) - b * penalty C (k / b) ≤ k * (1 - log k) / 2 := by
  have h := mul_le_mul_of_nonneg_left
    (le_max_left (k / b * (C + (log (k / b) - 1) / 2)) 0) hb.le
  change b * (k / b * (C + (log (k / b) - 1) / 2)) ≤ b * penalty C (k / b) at h
  rw [← mul_assoc, mul_div_cancel₀ _ hb.ne', log_div hk.ne' hb.ne'] at h
  linarith

/-- A positive coefficient index costs at most e √k after penalty and
the Cauchy factor. This is the scalar inequality in Spectral 4154–4159. -/
theorem penalty_bound_pos (C : ℝ) (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    exp (-(b : ℝ) * penalty C (k / (b : ℝ))) * (k.factorial : ℝ) *
      (exp C / √(b : ℝ))^k * exp ((k : ℝ)/2) ≤
      (√(k : ℝ))^k * exp 1 * √(k : ℝ) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) hf.ne', log_exp, log_pow,
    log_div (by positivity) (by positivity),log_exp,log_sqrt hb'.le,log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_sqrt hk'.le]
  linarith [log_factorial_bound k hk, penalty_log C hb' hk']

/-- Uniform cost per index on 0 ≤ k < b², including k = 0. -/
theorem penalty_bound_sharp (C : ℝ) (b k : ℕ) (hb : 2 ≤ b) (hk : k < b ^ 2) :
    exp (-(b : ℝ) * penalty C (k / (b : ℝ))) * (k.factorial : ℝ) *
      (exp C / √(b : ℝ))^k * exp ((k : ℝ)/2) ≤
      (√(k : ℝ))^k * exp 1 * (b : ℝ) := by
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b from le_trans (by norm_num) hb)
  rcases k.eq_zero_or_pos with h | h
  · subst k
    simpa [penalty_zero] using one_le_mul_of_one_le_of_one_le
      (one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)) hb₁
  refine (penalty_bound_pos C b k (lt_of_lt_of_le (by norm_num) hb) h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hk.le⟩)

end
end Erdos366.Hermite
