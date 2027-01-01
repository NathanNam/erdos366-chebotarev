import BandAbel
import Mathlib.Analysis.SpecialFunctions.Stirling
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Global366.PulsePNT

theorem logFact_weights (n : ℕ) :
    Real.log (Nat.factorial n) = ∑ m ∈ range (n+1), Λ m * ((n/m : ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiv : (range (n+1+1)).filter (fun m => m ∣ n+1) = (n+1).divisors := by
      ext m
      rw [mem_filter, mem_range, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.1), h.1⟩⟩
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih, ← ArithmeticFunction.vonMangoldt_sum, ← hdiv, sum_filter, add_comm]
    have hn : n / (n+1) = 0 := Nat.div_eq_of_lt (by omega)
    have he (m : ℕ) :
        Λ m * (((n+1)/m : ℕ):ℝ) = Λ m * ((n/m : ℕ):ℝ) + (if m ∣ n+1 then Λ m else 0) := by
      rw [Nat.succ_div]
      split <;> simp [*]
      ring
    simp_rw [he]
    rw [sum_add_distrib, sum_range_succ (f:=fun m => Λ m * ((n/m : ℕ):ℝ)) (n+1)]
    simp only [hn,Nat.cast_zero,mul_zero,add_zero]

def firstRows (N K : ℕ) : ℝ := ∑ k ∈ range K, ψ ((N:ℝ)/(k+1:ℕ))

theorem firstRows_eq (N K : ℕ) : firstRows N K =
    ∑ m ∈ range (N+1), Λ m * ((min K (N/m):ℕ):ℝ) := by
  unfold firstRows
  induction K with
  | zero => simp
  | succ K ih =>
    have he : ψ ((N:ℝ)/(K+1:ℕ)) = ∑ m ∈ range (N+1), if m ≤ N/(K+1) then Λ m else 0 := by
      rw [psi_eq_sum_Icc, Nat.floor_div_eq_div, ← Nat.range_succ_eq_Icc_zero, ← sum_filter]
      congr 1
      ext m
      rw [mem_range, mem_filter, mem_range]
      exact ⟨fun h => ⟨Nat.lt_succ_of_le ((Nat.le_of_lt_succ h).trans
        (Nat.div_le_self _ _)), Nat.le_of_lt_succ h⟩,fun h => Nat.lt_succ_of_le h.2⟩

    rw [sum_range_succ,ih,he,← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m = 0
    · simp [hm]
    have h : m ≤ N/(K+1) ↔ K+1 ≤ N/m := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    simp only [h]
    split
    · rw [min_eq_left (by omega),min_eq_left (by omega),Nat.cast_add,Nat.cast_one]
      ring
    · rw [min_eq_right (by omega),min_eq_right (by omega),add_zero]

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms logFact_weights
#print axioms firstRows_eq
