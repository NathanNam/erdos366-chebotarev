import MixedCut

namespace Sieve366
open Mixed366
set_option autoImplicit false
set_option exponentiation.threshold 12000

/-- The old tariff already pays 64 extra units at the prime 5. -/
theorem mass_lower {n : ℕ} (h5 : (n+1).factorization 5 = 5) :
    (n+1)^20 * 5^64 ≤ mass (n+1) := by
  apply Nat.le_of_dvd (mass_pos _)
  apply (Nat.factorization_le_iff_dvd (by positivity) (mass_pos _).ne').mp
  intro p
  rw [mass_val, Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    (by decide : Nat.Prime 5).factorization, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
  by_cases hp : 5 = p
  · subst p
    rw [h5]
    decide
  rw [ite_eq_right hp, mul_zero, add_zero]
  unfold units
  split_ifs <;> omega

/-- Exact integer comparison with the twentieth root of the improved budget. -/
theorem size_sharp {n : ℕ} (h5 : (n+1).factorization 5 = 5)
    (h : mass (n+1) * tax (n+1) n * 5^35 < 5 * 2^9111) :
    1000000 * (n+1) < 1127051 * 2^444 := by
  have hl := (mass_lower h5).trans (Nat.le_mul_of_pos_right _ (tax_pos (n+1) n))
  have hu := lt_of_le_of_lt (Nat.mul_le_mul_right (5^35) hl) h
  rw [mul_assoc, ← pow_add] at hu
  by_contra! bad
  have hpow := Nat.mul_le_mul_right (5^(64+35)) (Nat.pow_le_pow_left bad 20)
  rw [mul_pow 1000000, mul_assoc] at hpow
  exact (Nat.mul_lt_mul_of_pos_left hu (by decide : 0 < (1000000:ℕ)^20)).not_ge
    ((by decide : (1000000:ℕ)^20 * (5 * 2^9111) ≤
      (1127051 * 2^444)^20 * 5^(64+35)).trans hpow)

theorem size {n : ℕ} (h5 : (n+1).factorization 5 = 5)
    (h : mass (n+1) * tax (n+1) n * 5^35 < 5 * 2^9111) : n+1 < 2^445 := by
  have hs := size_sharp h5 h
  by_contra! bad
  exact hs.not_ge ((by decide : (1127051:ℕ) * 2^444 ≤ 1000000 * 2^445).trans
    (Nat.mul_le_mul_left _ bad))

end Sieve366

#print axioms Sieve366.mass_lower
#print axioms Sieve366.size_sharp
#print axioms Sieve366.size
