import I25Coeff

namespace Erdos366.Prices.Torus
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Gauss
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A X ν : Type} [Field K] [Field A]

/-- Coefficient integrality survives a finite product by convolution. -/
theorem integral_product {ι : Type} (P : ι → MvPolynomial ν K)
    (hi : ∀ i d, IsIntegral ℤ ((P i).coeff d)) (s : Finset ι) (d : ν →₀ ℕ) :
    IsIntegral ℤ ((∏ i ∈ s, P i).coeff d) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, MvPolynomial.coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert i s h ih =>
    rw [Finset.prod_insert h, MvPolynomial.coeff_mul]
    exact (integralClosure ℤ K).sum_mem fun e _ => (hi i e.1).mul (ih e.2)

/-- Integral polynomial tensors have integral coefficient tensors in every power. -/
theorem integral_power (P : X → MvPolynomial ν K)
    (hi : ∀ x d, IsIntegral ℤ ((P x).coeff d))
    (n : ℕ) (d : ν →₀ ℕ) (x : Fin n → X) : IsIntegral ℤ (coeff (tpow P n) d x) :=
  integral_product (P ∘ x) (fun j => hi (x j)) Finset.univ d

/-- The same coefficient tensor is used before or after a field embedding. -/
theorem map_coeff_power (i : K →+* A) (P : X → MvPolynomial ν K)
    (n : ℕ) (d : ν →₀ ℕ) :
    coeff (tpow (MvPolynomial.map i ∘ P) n) d = i ∘ coeff (tpow P n) d := by
  funext x
  simp only [Function.comp_apply, coeff, tpow_apply, ← map_prod, MvPolynomial.coeff_map]

theorem map_integral (i : K →+* A) (P : X → MvPolynomial ν K)
    (hi : ∀ x d, IsIntegral ℤ ((P x).coeff d)) :
    ∀ x d, IsIntegral ℤ (((MvPolynomial.map i ∘ P) x).coeff d) := by
  intro x d
  rw [Function.comp_apply, MvPolynomial.coeff_map]
  exact (hi x d).map i.toIntAlgHom

theorem map_ne_zero {R : Type} [CommRing R] (i : R →+* A) (hi : Function.Injective i)
    {P : X → MvPolynomial ν R} (hP : P ≠ 0) : MvPolynomial.map i ∘ P ≠ 0 := by
  intro h
  apply hP
  funext x
  apply MvPolynomial.map_injective i hi
  rw [Pi.zero_apply, map_zero]
  exact congrFun h x

end
end Erdos366.Prices.Torus
