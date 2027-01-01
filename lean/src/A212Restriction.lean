import A212Finite
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.PadicNorm

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith NumberField
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

/-- The finite-place normalization agrees with the rational p-adic
absolute value on every positive denominator, also at ramified places. -/
theorem restrict_nat (w : FinPlace K) (m : ℕ) :
    w.abv (m : K) = (padicNorm w.resPrime.val (m : ℚ) : ℝ) := by
  let : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q m hq ih =>
    let : Fact q.Prime := ⟨hq⟩
    rw [Nat.cast_mul, Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ih]
    by_cases h : w.resPrime.val = q
    · rw [← h, w.abv_resPrime, padicNorm.padicNorm_p w.resPrime.property.one_lt,
        Rat.cast_inv, Rat.cast_natCast]
    · rw [unit_of_avoids w (mt (Nat.prime_dvd_prime_iff_eq w.resPrime.property hq).mp h),
        padicNorm.padicNorm_of_prime_of_ne h, Rat.cast_one]

theorem restrict_inv (w : FinPlace K) (m : ℕ) :
    w.abv (1 / (m : K)) = (padicNorm w.resPrime.val (1 / (m : ℚ)) : ℝ) := by
  let : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  rw [map_div₀, map_one, restrict_nat, padicNorm.div, padicNorm.one, Rat.cast_div, Rat.cast_one]

theorem ratio_bound (w : FinPlace K) (m : ℕ) (z : 𝓞 K) :
    w.abv ((z : K) / m) ≤ (padicNorm w.resPrime.val (1 / (m : ℚ)) : ℝ) := by
  rw [← restrict_inv, map_div₀, map_div₀, map_one]
  exact div_le_div_of_nonneg_right (w.abv_le_one z) (w.abv.nonneg _)

end
end Erdos366.Prices.Approx
