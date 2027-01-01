import SK163Class
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Finset Erdos366.Skeleton.Prime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Transitivity and Frobenius covariance force one unit of mass on the
class and the same contribution for each label in that class. -/
theorem old_class_mass (σ : Gal(E/ℚ)) (p : Nat.Primes)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1) :
    ((oldClass σ).card : ℝ) * coefficient {σ} p.val =
      if oldClassPrime σ p.val then (1:ℝ) else 0 := by
  calc
    _ = ∑ τ ∈ oldClass σ, coefficient {τ} p.val := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun τ hτ => old_coefficient_conj σ τ ((oldClass_mem σ τ).mp hτ) p hu
    _ = ∑ v : PPlace E p.val, v.place.weight *
          (if oldClassPrime σ p.val then (1:ℝ) else 0) := by
      simp only [fun τ => old_coefficient_weight τ p hu]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      simp only [← mul_sum, sum_ite_eq, ← oldClassPrime_iff σ p hu v]
    _ = _ := by rw [← sum_mul,Global366.sum_weights,one_mul]

/-- At an unramified prime, a single Frobenius label receives exactly
the reciprocal of the class size if it occurs. At a ramified prime both
sides vanish, regardless of the Frobenius chosen by the library. -/
theorem old_coefficient_class (σ : Gal(E/ℚ)) (p : Nat.Primes) :
    coefficient {σ} p.val =
      if oldClassPrime σ p.val then 1 / ((oldClass σ).card : ℝ) else 0 := by
  by_cases hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1
  · apply mul_left_cancel₀ (oldClass_pos σ).ne'
    rw [old_class_mass σ p hu]
    split
    · rw [mul_one_div,div_self (oldClass_pos σ).ne']
    · rw [mul_zero]
  · have h : ¬oldClassPrime σ p.val := fun hm => hu hm.2.1
    rw [coefficient,ite_eq_right hu,ite_eq_right h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_class_mass
#print axioms Erdos366.Skeleton.Neutral.old_coefficient_class
