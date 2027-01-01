import ScanSlack

/-! Scalar comparisons in the component construction.
At two slots the inputs are (a,b) and (c,d) in the same row order.
The archimedean term for this pair of slots has coefficient -κ.
The unweighted cost below is input cost minus output cost for κ = 1.
The order arguments are real and can in particular be natural orders cast to ℝ.
-/

namespace Global366.SlotEnergy.Component
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def pairLoss (a b c d : ℝ) : ℝ :=
  min a b * min c d + max a b * max c d - (a*c + b*d)

/-- All four order orientations, including ties. -/
theorem pairLoss_formula (a b c d : ℝ) :
    pairLoss a b c d =
      max (a-b) 0 * max (d-c) 0 + max (b-a) 0 * max (c-d) 0 := by
  unfold pairLoss
  rcases le_total a b with h | h <;> rcases le_total c d with k | k
  · rw [min_eq_left h, max_eq_right h, min_eq_left k, max_eq_right k,
        max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr k)]
    ring
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k,
        max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr k),
        max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr k)]
    ring
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k,
        max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr k),
        max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr k)]
    ring
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k,
        max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr k)]
    ring

theorem pairLoss_nonneg (a b c d : ℝ) : 0 ≤ pairLoss a b c d := by
  rw [pairLoss_formula]
  exact add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))

theorem pairLoss_diagonal (a b : ℝ) : pairLoss a b a b = 0 := by
  unfold pairLoss
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self]
  · rw [min_eq_right h, max_eq_left h, add_comm, sub_self]

/-- Two exterior slots of a comparison can both have positive order.
Only the signs of the gaps matter. -/
theorem pairLoss_exterior {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    pairLoss a b c d = 0 := by
  unfold pairLoss
  rw [min_eq_left ha, max_eq_right ha, min_eq_left hc, max_eq_right hc, sub_self]

/-- Either the comparison sees two exterior slots, or the two slots
are in disconnected components so that the kernel has zero weight. -/
theorem pairLoss_remote {a b c d κ : ℝ}
    (h : (a ≤ b ∧ c ≤ d) ∨ κ = 0) : κ * pairLoss a b c d = 0 := by
  rcases h with ⟨ha,hc⟩ | hκ
  · rw [pairLoss_exterior ha hc, mul_zero]
  · rw [hκ, zero_mul]

theorem pairLoss_one_exterior (a b : ℝ) {c d : ℝ} (hc : c ≤ d) :
    pairLoss a b c d = max (a-b) 0 * (d-c) := by
  rw [pairLoss_formula, max_eq_right (sub_nonpos.mpr hc),
      max_eq_left (sub_nonneg.mpr hc), mul_zero, add_zero]

/-- At a fixed core slot the positive gaps sum to the exact order drop. -/
theorem sink_drop (u v : ℕ → ℝ) (N : ℕ)
    (step : ∀ i < N, u (i+1) = min (u i) (v i)) :
    (∑ i ∈ range N, max (u i - v i) 0) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih (fun i h => step i (Nat.lt_succ_of_lt h)), step N (by omega)]
    rcases le_total (u N) (v N) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring

/-- The cost for one core/exterior pair is uniform in the number of
comparisons. B bounds the exterior gap and κ is the common kernel weight. -/
theorem sink_pair_bound (u v c d : ℕ → ℝ) (N : ℕ) {κ B : ℝ}
    (hk : 0 ≤ κ) (hB : 0 ≤ B) (hn : 0 ≤ u N)
    (step : ∀ i < N, u (i+1) = min (u i) (v i))
    (ext : ∀ i < N, c i ≤ d i ∧ d i - c i ≤ B) :
    (∑ i ∈ range N, κ * pairLoss (u i) (v i) (c i) (d i)) ≤ κ * (u 0 * B) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hk
  calc
    _ ≤ ∑ i ∈ range N, max (u i - v i) 0 * B := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hx,hy⟩ := ext i (mem_range.mp hi)
      rw [pairLoss_one_exterior _ _ hx]
      exact mul_le_mul_of_nonneg_left hy (le_max_right _ _)
    _ = (u 0 - u N) * B := by rw [← sum_mul, sink_drop u v N step]
    _ ≤ u 0 * B := mul_le_mul_of_nonneg_right (sub_le_self _ hn) hB

end
end Global366.SlotEnergy.Component

#print axioms Global366.SlotEnergy.Component.pairLoss_formula
#print axioms Global366.SlotEnergy.Component.pairLoss_nonneg
#print axioms Global366.SlotEnergy.Component.pairLoss_diagonal
#print axioms Global366.SlotEnergy.Component.pairLoss_exterior
#print axioms Global366.SlotEnergy.Component.pairLoss_remote
#print axioms Global366.SlotEnergy.Component.pairLoss_one_exterior
#print axioms Global366.SlotEnergy.Component.sink_drop
#print axioms Global366.SlotEnergy.Component.sink_pair_bound
