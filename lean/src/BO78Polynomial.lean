import BN78Finish

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Polynomial IsLocalRing

variable {R : Type} [CommRing R] {b : ℕ} {π : R}

/-- Defining polynomial of the batch ring, locally and globally. -/
def equation (b : ℕ) (π : R) : R[X] := X ^ b - C π

theorem constant_eq (h : 0 < b) (π : R) : (equation b π).coeff 0 = -π := by
  rw [equation,coeff_sub,coeff_X_pow,ite_eq_right h.ne,coeff_C_zero,zero_sub]

variable [IsDomain R]

theorem degree_eq (h : 0 < b) (π : R) : (equation b π).degree = b :=
  degree_X_pow_sub_C h π

theorem positive_deg (h : 0 < b) (π : R) : 0 < (equation b π).degree := by
  rw [degree_eq h]
  exact_mod_cast h

omit [IsDomain R] in
theorem monic_eqn (h : 0 < b) (π : R) : (equation b π).Monic :=
  monic_X_pow_sub_C π h.ne'

variable [IsDiscreteValuationRing R]

theorem lower_coeff (h : 0 < b) (hp : Irreducible π) (i : ℕ)
    (hi : (i : WithBot ℕ) < (equation b π).degree) :
    (equation b π).coeff i ∈ maximalIdeal R := by
  rw [degree_eq h] at hi
  have li : i < b := by exact_mod_cast hi
  rw [hp.maximalIdeal_eq,Ideal.mem_span_singleton]
  by_cases z : i = 0
  · rw [z,constant_eq h]
    exact dvd_neg.mpr dvd_rfl
  rw [equation,coeff_sub,coeff_X_pow,ite_eq_right li.ne,coeff_C,ite_eq_right z,sub_zero]
  exact dvd_zero _

theorem constant_exact (h : 0 < b) (hp : Irreducible π) :
    (equation b π).coeff 0 ∉ maximalIdeal R ^ 2 := by
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    constant_eq h,dvd_neg,pow_two]
  rintro ⟨y,e⟩
  have hy : 1 = π*y := mul_left_cancel₀ hp.ne_zero (by rw [mul_one,← mul_assoc];exact e)
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨y,hy⟩)

/-- The prime is in R[X], prior to any passage to the fraction field. -/
theorem equation_prime (h : 0 < b) (hp : Irreducible π) : Prime (equation b π) := by
  have m := monic_eqn h π
  have e : (equation b π).leadingCoeff ∉ maximalIdeal R := by
    rw [m.leadingCoeff,hp.maximalIdeal_eq,Ideal.mem_span_singleton]
    exact fun d => hp.not_isUnit (isUnit_of_dvd_one d)
  exact (irreducible_of_eisenstein_criterion (inferInstance : (maximalIdeal R).IsPrime)
    e (lower_coeff h hp) (positive_deg h π) (constant_exact h hp) m.isPrimitive).prime

end
end Erdos366.RingGate
