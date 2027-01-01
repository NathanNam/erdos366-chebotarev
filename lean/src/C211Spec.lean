import C211SpecDef

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Gauss
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K ν X : Type} [Field K]

theorem atOne_ne {S : X → MvPolynomial (Option ν) K} (h : atOne S ≠ 0) : S ≠ 0 := by
  intro e
  apply h
  subst S
  funext x
  simp [atOne]

/-- Specialization commutes with tensor powers, including the zeroth power. -/
theorem atOne_power (S : X → MvPolynomial (Option ν) K) (n : ℕ) :
    tpow (atOne S) n = atOne (tpow S n) := by
  funext x
  simp only [atOne, tpow_apply, map_prod, Polynomial.eval_prod]

/-- The D-degree never exceeds n times the input total degree bound. -/
theorem degree_power (S : X → MvPolynomial (Option ν) K) {D : ℕ}
    (hD : ∀ x, (S x).totalDegree ≤ D) (n : ℕ) (x : Fin n → X) :
    (MvPolynomial.optionEquivLeft K ν (tpow S n x)).natDegree ≤ n * D := by
  rw [MvPolynomial.natDegree_optionEquivLeft]
  calc
    _ ≤ (tpow S n x).totalDegree := MvPolynomial.degreeOf_le_totalDegree _ _
    _ ≤ ∑ j, (S (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Fin n, D := Finset.sum_le_sum fun j _ => hD (x j)
    _ = n * D := by simp

/-- Prices 1506–1512 in the one-variable case D = 1.
The full range includes all missing and zero coefficients. -/
theorem split_coeff (S : X → MvPolynomial (Option ν) K) {D : ℕ}
    (hD : ∀ x, (S x).totalDegree ≤ D) (n : ℕ) (d : ν →₀ ℕ) :
    coeff (tpow (atOne S) n) d =
      ∑ b ∈ Finset.range (n * D + 1), coeff (tpow S n) (extend d b) := by
  rw [atOne_power]
  funext x
  rw [Finset.sum_apply]
  change (Polynomial.eval 1 (MvPolynomial.optionEquivLeft K ν (tpow S n x))).coeff d = _
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (degree_power S hD n x)) 1]
  simp only [one_pow, mul_one, MvPolynomial.coeff_sum, MvPolynomial.optionEquivLeft_coeff_coeff,
    coeff, extend]

end
end Erdos366.Prices.Cut
