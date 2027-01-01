import FiniteSource

/-! Two order-list computations in the one-mark case. -/
namespace Global366.SlotEnergy.FiniteSource
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- Within a step of width d, the two gaps at interior index j
give 2*j*(d-j). Including the zero endpoint does not change the sum. -/
theorem clipping_sum (d : ℕ) :
    (∑ j ∈ range d, 2*(j:ℝ)*((d:ℝ)-j)) =
      d*((d:ℝ)^2-1)/3 := by
  have hh (k : ℕ) :
      (∑ j ∈ range k, 2*(j:ℝ)) = (k:ℝ)*(k-1:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    push_cast
    have h (j : ℕ) :
        2*(j:ℝ)*((d:ℝ)+1-j) = 2*(j:ℝ)*((d:ℝ)-j)+2*j := by ring
    simp_rw [h]
    rw [sum_add_distrib, ih,hh d]
    ring

/-- Number of auxiliary coordinates moved per label in both directions. -/
theorem exchange_sum (m d : ℕ) :
    (∑ j ∈ range m, 2*((m:ℝ)*d - j*d)) = (d:ℝ)*m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have h (j : ℕ) :
        2*(((m:ℝ)+1)*d - j*d) = 2*((m:ℝ)*d - j*d)+2*d := by ring
    simp_rw [h]
    rw [sum_add_distrib, ih, sum_const, card_range,nsmul_eq_mul]
    ring

theorem clipping_cap (D : ℝ) (hu : D ≤ 2) :
    D * 16 * (∑ j ∈ range (2^251), 2*(j:ℝ)*(((2^251:ℕ):ℝ)-j)) ≤
      (2 / (4 * 16^2)) * Orders.J degree := by
  rw [clipping_sum]
  have h : (0:ℝ) ≤ ((2^251:ℕ):ℝ) * (((2^251:ℕ):ℝ)^2-1)/3 := by norm_num
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 16)) h)
  norm_num [degree,Orders.J]

end
end Global366.SlotEnergy.FiniteSource
#print axioms Global366.SlotEnergy.FiniteSource.clipping_sum
#print axioms Global366.SlotEnergy.FiniteSource.exchange_sum
#print axioms Global366.SlotEnergy.FiniteSource.clipping_cap
