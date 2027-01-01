import BandConstantBase
import Mathlib.Analysis.SpecialFunctions.Stirling
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Global366.PulsePNT

theorem extraRows (n K : ℕ) (hk : 0 < K) :
    Real.log (Nat.factorial (n*K)) - firstRows (n*K) K =
      ∑ m ∈ range (n+1), Λ m * (((n*K/m : ℕ):ℝ)-K) := by
  rw [logFact_weights,firstRows_eq,← sum_sub_distrib]
  have hs : range (n+1) ⊆ range (n*K+1) := range_mono (by gcongr; exact Nat.le_mul_of_pos_right n hk)
  rw [← sum_subset hs]
  · refine sum_congr rfl fun m hm => ?_
    by_cases h : m = 0
    · simp [h]
    have h' : K ≤ n*K/m := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm K]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hm)))
    rw [min_eq_left h', mul_sub]
  · intro m _ hm
    have hm' : n < m := by rw [mem_range] at hm; omega
    have h' : n*K/m < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm K]; exact Nat.mul_lt_mul_of_pos_right hm' hk)
    rw [min_eq_right h'.le, sub_self]

theorem row_error (n K : ℕ) (hk : 0 < K) :
    |((n*K:ℕ):ℝ) * harmonic n - (K:ℝ) * ψ n -
      (Real.log (Nat.factorial (n*K)) - firstRows (n*K) K)| ≤ ψ n := by
  rw [extraRows n K hk,harmonic,psi_eq_sum_Icc,Nat.floor_natCast,← Nat.range_succ_eq_Icc_zero,
    mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m _ => ?_
  rw [show ((n*K:ℕ):ℝ)*(Λ m / (m:ℝ)) - (K:ℝ)*Λ m -
      Λ m * (((n*K/m : ℕ):ℝ)-K) =
      Λ m * (((n*K:ℕ):ℝ)/m - (((n*K)/m:ℕ):ℝ)) by ring]
  have h₁ := Nat.floor_le (show 0 ≤ ((n*K:ℕ):ℝ)/m by positivity)
  have h₂ := Nat.lt_floor_add_one (((n*K:ℕ):ℝ)/m)
  rw [Nat.floor_div_eq_div] at h₁ h₂
  rw [abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr h₁))]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (by linarith)

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms extraRows
#print axioms row_error
