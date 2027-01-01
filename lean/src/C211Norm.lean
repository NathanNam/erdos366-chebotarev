import U211Realize

namespace Erdos366.Prices.Cut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The surviving terms cost at most their count times their common Frobenius
bound. This version also handles the empty sum, with an exact zero bound. -/
theorem norm_sum {K X : Type} [Field K] [Fintype X] (σ : K →+* ℂ)
    (J : Finset ℕ) (U : ℕ → X → K) (B : ℝ)
    (h : ∀ b ∈ J, (∑ x, ‖σ (U b x)‖ ^ 2) ≤ Real.exp (2 * B)) :
    Real.sqrt (∑ x, ‖σ ((∑ b ∈ J, U b) x)‖ ^ 2) ≤ J.card * Real.exp B := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    _ ≤ ∑ x, (J.card : ℝ) * ∑ b ∈ J, ‖σ (U b x)‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_apply, map_sum]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J (fun b => σ (U b x))) 2).trans
      simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun b => ‖σ (U b x)‖)
    _ = (J.card : ℝ) * ∑ b ∈ J, ∑ x, ‖σ (U b x)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (J.card : ℝ) * (J.card • Real.exp (2 * B)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul J _ _ h) (Nat.cast_nonneg _)
    _ = ((J.card : ℝ) * Real.exp B) ^ 2 := by
      rw [nsmul_eq_mul, two_mul, Real.exp_add]
      ring

/-- Prices, lines 1549–1556. Failure of every cut bounds the cost of a
surviving term. A zero mass contributes nothing without any division by it. -/
theorem mass_bound {I : Type} [Fintype I] (m c scores : I → ℝ)
    {t C δ M : ℝ} {n : ℕ} (ht : 0 < t) (hn : 0 < n) (hm : ∀ i, 0 ≤ m i)
    (h : ∀ i, C - δ < c i + scores i / n) :
    n * M - (∑ i, (m i / t) * scores i) ≤ n * (M + ∑ i, (m i / t) * (c i - C + δ)) := by
  rw [sub_eq_add_neg, mul_add, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi := (lt_div_iff₀ hp).mp ((sub_lt_iff_lt_add').mpr (h i))
  rw [mul_left_comm, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (div_nonneg (hm i) ht.le)

end
end Erdos366.Prices.Cut
