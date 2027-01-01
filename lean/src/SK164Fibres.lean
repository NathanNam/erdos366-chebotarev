import SK163Subset

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Finset Erdos366.Skeleton.Prime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

omit [IsGalois ℚ E] in
/-- Split an arbitrary subset into labels before summing over rational primes. -/
theorem old_log_add (S : Finset (Gal(E/ℚ))) (t : ℝ) :
    logSum S t = ∑ σ ∈ S, logSum {σ} t := by
  unfold logSum
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun n _ => ?_
  rw [old_coefficient_sum, sum_mul]

/-- Pass from the unramified class sum to a label sum, dividing exactly
once by the cardinality of its conjugacy class. -/
theorem old_log_term (σ : Gal(E/ℚ)) (t : ℝ) :
    logSum {σ} t =
      (∑ n ∈ Finset.range (⌊t⌋₊+1),
        (if oldClassPrime σ n then (1:ℝ) else 0) * Real.log n) / ((oldClass σ).card : ℝ) := by
  rw [logSum, sum_filter, Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : Nat.Prime n
  · have he : coefficient {σ} n =
        if oldClassPrime σ n then 1 / ((oldClass σ).card : ℝ) else 0 :=
      old_coefficient_class σ ⟨n, hp⟩
    rw [ite_eq_left hp, he]
    split <;> ring
  · have hn : ¬oldClassPrime σ n := fun h => hp h.1
    simp [hp, hn]

/-- A sequence on all naturals for the two partial summations. -/
def oldWeight (S : Finset (Gal(E/ℚ))) (n : ℕ) : ℝ :=
  if Nat.Prime n then coefficient S n * Real.log n else 0

/-- At an unramified prime the numerator of the coefficient counts a
subset of the class. The ramified and composite contributions vanish. -/
theorem oldWeight_le (S : Finset (Gal(E/ℚ))) (n : ℕ) (hn : 2 ≤ n) :
    |oldWeight S n| ≤ Real.log n := by
  have hlog : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  unfold oldWeight
  by_cases hp : Nat.Prime n
  · rw [ite_eq_left hp]
    by_cases hu : ∀ v : FinPlace E, v.resPrime.val = n → v.e = 1
    · let : Fact n.Prime := ⟨hp⟩
      let v : PPlace E n := Classical.ofNonempty
      have he : coefficient S n =
          ((S ∩ oldClass (frob v.val)).card : ℝ) / ((oldClass (frob v.val)).card : ℝ) :=
        old_coefficient_subset S ⟨n, hp⟩ v hu
      have hle : coefficient S n ≤ 1 := by
        rw [he, div_le_iff₀ (oldClass_pos _), one_mul]
        exact_mod_cast card_le_card inter_subset_right
      have hpos : 0 ≤ coefficient S n := by rw [he]; positivity
      rw [abs_of_nonneg (mul_nonneg hpos hlog)]
      exact (mul_le_mul_of_nonneg_right hle hlog).trans_eq (one_mul _)
    · rw [coefficient, ite_eq_right hu, zero_mul, abs_zero]
      exact hlog
  · rw [ite_eq_right hp, abs_zero]
    exact hlog

omit [IsGalois ℚ E] in
theorem oldWeight_sum (S : Finset (Gal(E/ℚ))) (t : ℝ) :
    (∑ n ∈ Finset.range (⌊t⌋₊+1), oldWeight S n) = logSum S t := by
  rw [logSum, sum_filter]
  rfl

omit [IsGalois ℚ E] in
theorem oldWeight_interval (S : Finset (Gal(E/ℚ))) (J : Set ℝ) :
    (∑ n ∈ Finset.range (⌊sSup J⌋₊+1) with (Nat.cast n : ℝ) ∈ J, (n:ℝ)⁻¹ * oldWeight S n) =
      intervalSum S J := by
  rw [intervalSum, sum_filter, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : Nat.Prime n
  · simp only [oldWeight, hp, ite_true, true_and, inv_mul_eq_div, mul_div_assoc]
  · simp [oldWeight,hp]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_log_add
#print axioms Erdos366.Skeleton.Neutral.old_log_term
#print axioms Erdos366.Skeleton.Neutral.oldWeight
#print axioms Erdos366.Skeleton.Neutral.oldWeight_le
#print axioms Erdos366.Skeleton.Neutral.oldWeight_sum
#print axioms Erdos366.Skeleton.Neutral.oldWeight_interval
