import H57LiftBase
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open MvPolynomial
variable {n : Type} [Fintype n] {R : Type} [CommRing R]
  [Algebra ℚ R]

omit [Algebra ℚ R] in
theorem linearR_pow (y : n → R) (k : n →₀ ℕ) (j : ℕ) :
    ((linearR y)^j).coeff k =
      if ∑ i, k i = j then (k.multinomial : R) * ∏ i, (y i) ^ k i else 0 := by
  have he : linearR y = ∑ i, y i • (X i : MvPolynomial n R) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,mul_comm]
  rw [he, coeff_linearCombination_X_pow_of_fintype,
    Finsupp.sum_fintype _ _ (fun _ => rfl),Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem inverse_factorial_R (d : ℕ) :
    algebraMap ℚ R ((d.factorial : ℚ)⁻¹) * (d.factorial : R) = 1 := by
  have hn : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hn, map_one]

theorem hermiteR_monomial [DecidableEq n] (b : ℕ) (y : n → R) (k : n →₀ ℕ) :
    hermiteR b y 0 k = ∏ i, y i ^ k i := by
  have he : generatorR b y 0 = linearR y := by
    simp [generatorR,-RingHom.map_rat_algebraMap]
  have hs : ((∏ i, (k i).factorial : ℕ) : R) * (k.multinomial : R) =
      ((∑ i, k i).factorial : R) := by
    rw [← Nat.cast_mul, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ k.support),
      Nat.multinomial_spec]
  rw [hermiteR, he, truncR, coeff_sum,
    Finset.sum_eq_single_of_mem (∑ i, k i) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [coeff_C_mul,linearR_pow,ite_eq_left rfl, mul_left_comm,
      ← mul_assoc _ _ (∏ i, (y i) ^ k i), hs, ← mul_assoc,inverse_factorial_R,one_mul]
  intro j _ hj
  rw [coeff_C_mul,linearR_pow,ite_eq_right (Ne.symm hj),mul_zero]

/-- A specialization applies even if the polynomials y, Z are over an
auxiliary coefficient ring. Only rational scalars are required in the target ring. -/
theorem hermiteR_specialize {S : Type} [CommRing S] [Algebra ℚ S] [DecidableEq n]
    (f : R →+* S) (b : ℕ) (y : n → R) (Z : Matrix n n R) (k : n →₀ ℕ)
    (hz : ∀ i j, f (Z i j) = 0) :
    f (hermiteR b y Z k) = ∏ i, f (y i) ^ k i := by
  have he : Z.map f = 0 := Matrix.ext fun i j => hz i j
  rw [hermiteR_map,he,hermiteR_monomial]
  rfl

end
end Erdos366.Hermite
