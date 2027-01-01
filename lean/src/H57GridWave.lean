import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MvPolynomial

variable {d : ℕ} {ζ : ℂ}

theorem grid_geom_cancel (hz : IsPrimitiveRoot ζ d) {m k : ℕ}
    (hm : m < d) (hk : k < d) (hne : m ≠ k) :
    ∑ j : Fin d, (ζ ^ m) ^ (j : ℕ) / (ζ ^ k) ^ (j : ℕ) = 0 := by
  have h : ζ ^ m / ζ ^ k ≠ 1 := fun e =>
    hne (hz.pow_inj hm hk ((div_eq_one_iff_eq (pow_ne_zero k (hz.ne_zero (by omega)))).mp e))
  have hu (j : ℕ) : (ζ ^ j) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have ht : (ζ ^ m / ζ ^ k) ^ d = 1 := by
    rw [div_pow,hu,hu,div_one]
  simp only [← div_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ m / ζ ^ k) ^ j),
    geom_sum_eq h,ht,sub_self,zero_div]

variable {n : Type} [Fintype n]

def gridWave (ζ : ℂ) (k : n →₀ ℕ) (a : n → Fin d) : ℂ :=
  ∏ i, (ζ ^ k i) ^ (a i : ℕ)

theorem gridWave_unit (hz : IsPrimitiveRoot ζ d) (hd : 0 < d)
    (k : n →₀ ℕ) (a : n → Fin d) : ‖gridWave ζ k a‖ = 1 := by
  rw [gridWave, norm_prod]
  exact Finset.prod_eq_one fun i _ => by
    rw [norm_pow,norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hd.ne',one_pow,one_pow]

theorem gridWave_cancel [DecidableEq n] (hz : IsPrimitiveRoot ζ d)
    {m k : n →₀ ℕ} (hm : ∀ i, m i < d) (hk : ∀ i, k i < d) (hne : m ≠ k) :
    ∑ a : n → Fin d, gridWave ζ m a / gridWave ζ k a = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ k i := by
    by_contra! h
    exact hne (Finsupp.ext h)
  have h : (∏ i : n, ∑ j : Fin d, (ζ ^ m i) ^ (j : ℕ) / (ζ ^ k i) ^ (j : ℕ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (grid_geom_cancel hz (hm i) (hk i) hi)
  rw [Fintype.prod_sum] at h
  simpa only [Finset.prod_div_distrib,gridWave] using h

end
end Erdos366.Hermite
