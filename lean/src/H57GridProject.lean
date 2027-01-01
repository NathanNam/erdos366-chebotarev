import H57GridWave
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MvPolynomial

variable {n : Type} [Fintype n] {d : ℕ} {ζ : ℂ}

def gridPoint (r : n → ℝ) (ζ : ℂ) (a : n → Fin d) (i : n) : ℂ :=
  (r i : ℂ) * ζ ^ (a i : ℕ)

theorem grid_monomial (r : n → ℝ) (ζ : ℂ) (a : n → Fin d) (m : n →₀ ℕ) :
    ∏ i ∈ m.support, gridPoint r ζ a i ^ m i =
      (∏ i, (r i : ℂ) ^ m i) * gridWave ζ m a := by
  rw [gridWave, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, gridPoint r ζ a i ^ m i := Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [gridPoint,mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]

theorem grid_terms (P : MvPolynomial n ℂ) (k : n →₀ ℕ) (r : n → ℝ)
    (ζ : ℂ) (a : n → Fin d) :
    eval (gridPoint r ζ a) P / gridWave ζ k a =
      ∑ m ∈ P.support, (P.coeff m * ∏ i, (r i : ℂ) ^ m i) *
        (gridWave ζ m a / gridWave ζ k a) := by
  rw [eval_eq,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [grid_monomial,div_eq_mul_inv,mul_assoc,mul_assoc,mul_assoc]

/-- Project onto one multi-index by averaging on a finite grid.
Factors of radius zero cause no division. -/
theorem grid_project [DecidableEq n] (P : MvPolynomial n ℂ) (k : n →₀ ℕ) (r : n → ℝ)
    (hz : IsPrimitiveRoot ζ d) (hd : 0 < d) (hk : ∀ i, k i < d)
    (hP : ∀ m ∈ P.support, ∀ i, m i < d) :
    ∑ a : n → Fin d, eval (gridPoint r ζ a) P / gridWave ζ k a =
      (Fintype.card (n → Fin d) : ℂ) * (P.coeff k * ∏ i, (r i : ℂ) ^ k i) := by
  simp only [grid_terms]
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · have h (a : n → Fin d) : gridWave ζ k a ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [gridWave_unit hz hd]; exact one_ne_zero)
    simp only [div_self (h _),mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · intro m hm hne
    rw [← Finset.mul_sum, gridWave_cancel hz (hP m hm) hk hne, mul_zero]
  · intro hk'
    simp only [MvPolynomial.notMem_support_iff.mp hk',zero_mul,Finset.sum_const_zero]

end
end Erdos366.Hermite
