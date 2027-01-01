import MixedCut

namespace Sieve366
open Mixed366 Weighted93 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

def Pay : Prop := ∀ {n : ℕ}, 2^182 ≤ n → Nat.Full 2 n → Nat.Full 3 (n+1) →
    (n+1).factorization 5 = 5 →
    unitCost * (log (mass (n+1)) + (atTwo (n+1) : ℝ) * log 2 +
      (atThree (n+1) n : ℝ) * log 3 + 35 * log 5) < 5.28323

variable {n : ℕ}

/-- Charge an extra 35 units at 5, leaving the same overall ceiling. -/
theorem ceiling (pay : Pay) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h5 : (n+1).factorization 5 = 5) :
    mass (n+1) * tax (n+1) n * 5^35 < 5*2^9111 := by
  by_cases hn : 2^182 ≤ n
  · by_contra! bad
    have hl := log_le_log (by positivity : (0:ℝ) < 5*2^9111)
      (by exact_mod_cast bad : (5:ℝ)*2^9111 ≤ (mass (n+1):ℝ) * tax (n+1) n * 5^35)
    have hh : (0:ℝ) < mass (n+1) := by exact_mod_cast mass_pos _
    unfold tax at hl
    push_cast at hl
    rw [log_mul (by norm_num) (by positivity), log_pow,
      log_mul (by positivity) (by positivity), log_mul hh.ne' (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hl
    push_cast at hl
    have h := pay hn hf hg h5
    have l5 : (1.609:ℝ) ≤ log 5 := by beal_num
    unfold unitCost at h
    linarith only [h,hl,log_two_gt_d9,l5]
  have h := (small_mass (Nat.succ_pos n)).trans
    (Nat.pow_le_pow_left (show n+1 ≤ 2^182 by omega) 38)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right (5^35) (Nat.mul_le_mul h (tax_bound _ _))) (by decide)

/-- The residual mass already contributes 5^4 in the exponent-five case. -/
theorem weight_bound (pay : Pay) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h5 : (n+1).factorization 5 = 5) : weight (n+1) < 2^903 := by
  by_contra! hi
  have hr : 5^4 ≤ rest (n+1) := Nat.le_of_dvd (rest_pos _)
    (rest_dvd (n+1) (by decide : Nat.Prime 5) 4 (by rw [h5]; decide))
  have hl := hr.trans (Nat.le_mul_of_pos_right _ (tax_pos (n+1) n))
  have z := Sieve366.ceiling pay hf hg h5
  rw [mass_split hg, mul_assoc (weight (n+1)^10) (rest (n+1)) (tax (n+1) n)] at z
  exact z.not_ge ((by decide : 5*2^9111 ≤ ((2:ℕ)^903)^10 * 5^4 * 5^35).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hi 10) hl)))

end
end Sieve366

#print axioms Sieve366.Pay
#print axioms Sieve366.ceiling
#print axioms Sieve366.weight_bound
