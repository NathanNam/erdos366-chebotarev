import A212DenProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.Prices.Approx
open Real
noncomputable section
set_option autoImplicit false

/-- With a = δ/(2L), the exponent is floor(nδ/(2L log p)) as in Prices 2.12. -/
def auxPower (a : ℝ) (n : ℕ) (p : Nat.Primes) : ℕ :=
  ⌊(n : ℝ) * a / log (p.val : ℝ)⌋₊

theorem auxPower_bounds {a : ℝ} (ha : 0 < a) (n : ℕ) (p : Nat.Primes) :
    (n : ℝ) * a - log (p.val : ℝ) ≤ (auxPower a n p : ℝ) * log (p.val : ℝ) ∧
      (auxPower a n p : ℝ) * log (p.val : ℝ) ≤ (n : ℝ) * a := by
  have hp : 0 < log (p.val : ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  unfold auxPower
  constructor
  · have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((n : ℝ) * a / log (p.val : ℝ)))
    rw [add_mul, one_mul] at h
    exact sub_le_iff_le_add.mpr h.le
  · exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg
      (mul_nonneg (Nat.cast_nonneg n) ha.le) hp.le))

/-- Uniform finite-n bounds, losing at most one log p per prime in the lower bound. -/
theorem den_growth (P : Finset Nat.Primes) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (n : ℝ) * (P.card * a) - (∑ p ∈ P, log (p.val : ℝ)) ≤
      log (primeProduct P (auxPower a n) : ℝ) ∧
      log (primeProduct P (auxPower a n) : ℝ) ≤ (n : ℝ) * (P.card * a) := by
  have hc : (n : ℝ) * (P.card * a) = ∑ _p ∈ P, (n : ℝ) * a := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  rw [primeProduct_log, hc, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum (fun p _ => (auxPower_bounds ha n p).1),
    Finset.sum_le_sum (fun p _ => (auxPower_bounds ha n p).2)⟩

theorem den_aux (P : Finset Nat.Primes) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) (p : Nat.Primes) (hp : p ∈ P) :
    L / (n : ℝ) *
      log (padicNorm p.val (1 / (primeProduct P (auxPower (δ / (2 * L)) n) : ℚ)) : ℝ)
        ≤ δ / 2 := by
  have ha : 0 < δ / (2 * L) := div_pos hδ (mul_pos zero_lt_two hL)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [primeProduct_aux _ _ hp]
  refine (mul_le_mul_of_nonneg_left (auxPower_bounds ha n p).2 (div_pos hL hn').le).trans_eq ?_
  field_simp

end
end Erdos366.Prices.Approx
