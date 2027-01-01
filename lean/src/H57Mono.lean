import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.Complex.Basic
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MvPolynomial

variable {n : Type} [Fintype n]

def linearG (y : n → ℂ) : MvPolynomial n ℂ := ∑ i, X i * C (y i)

theorem linearG_pow (y : n → ℂ) (k : n →₀ ℕ) (j : ℕ) :
    ((linearG y)^j).coeff k =
      if ∑ i, k i = j then (k.multinomial : ℂ) * ∏ i, (y i) ^ k i else 0 := by
  have he : linearG y = ∑ i, y i • (X i : MvPolynomial n ℂ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,mul_comm]
  rw [he, coeff_linearCombination_X_pow_of_fintype,
    Finsupp.sum_fintype _ _ (fun _ => rfl),Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- At Z = 0 the Hermite coefficient recovers exactly the monomial.
The exponential series can be cut off at any N above the total degree. -/
theorem monomial_value [DecidableEq n] (y : n → ℂ) (k : n →₀ ℕ) (N : ℕ)
    (hN : ∑ i, k i < N) :
    ((∏ i, (k i).factorial : ℕ) : ℂ) *
      (∑ j ∈ Finset.range N, C ((j.factorial : ℂ)⁻¹) * (linearG y)^j).coeff k =
        ∏ i, (y i) ^ k i := by
  have hs : ((∏ i, (k i).factorial : ℕ) : ℂ) * (k.multinomial : ℂ) =
      ((∑ i, k i).factorial : ℂ) := by
    rw [← Nat.cast_mul, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ k.support),
      Nat.multinomial_spec]
  have hn : ((∑ i, k i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [coeff_sum, Finset.sum_eq_single_of_mem (∑ i, k i) (Finset.mem_range.mpr hN)]
  · rw [coeff_C_mul,linearG_pow,ite_eq_left rfl, mul_left_comm,← mul_assoc _ _ (∏ i, (y i) ^ k i),
      hs, inv_mul_cancel_left₀ hn]
  intro j _ hj
  rw [coeff_C_mul,linearG_pow,ite_eq_right (Ne.symm hj),mul_zero]

end
end Erdos366.Hermite
