import J57ErrorBound
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix
variable {n : Type}
variable {s s' a t v : n → ℂ} {c H h V δ E : ℝ}
variable {D : ℂ}

theorem one_gate (hd : ‖D‖ ≤ 1) : ‖1 - D‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

/-- Scalar estimate for the coefficient discrepancy after multiplying
by the factor 1-D. The old coefficient is bounded by c. -/
theorem gate_entry {x y : ℂ} (hd : ‖D‖ ≤ 1) (hy : ‖y‖ ≤ c)
    (he : ‖x - y‖ ≤ δ) : ‖(1 - D) * x - y‖ ≤ 2 * δ + c * ‖D‖ := by
  rw [show (1 - D) * x - y = (1 - D) * (x - y) - y * D by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (one_gate hd) he (norm_nonneg _) (by norm_num))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

/-- The gated approximate transmission part contributes at most
2(c+1) per entry, regardless of the assignment. -/
theorem gate_size {x y : ℂ} (hd : ‖D‖ ≤ 1) (hy : ‖y‖ ≤ c) (hδ1 : δ ≤ 1)
    (he : ‖x - y‖ ≤ δ) : ‖(1 - D) * x‖ ≤ 2 * (c+1) := by
  have h : ‖x‖ ≤ c + 1 := by
    calc
      ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hy (he.trans hδ1))
  exact (norm_mul_le _ _).trans (mul_le_mul (one_gate hd) h (norm_nonneg _) (by norm_num))

variable [Fintype n] [DecidableEq n]

/-- Separate the transmitted error from the discrepancies in the
three coefficient matrices, using the ideal input in the latter. -/
theorem error_split (B' B : Triple n ℂ) (s' s a t v : n → ℂ) (D : ℂ) :
    act B' v D s' a t - act B v 0 s a t =
      diagonal v *ᵥ (s' - s) + ((1-D) • B'.A) *ᵥ (s'-s) +
        (((1-D) • B'.A - B.A) *ᵥ s + ((1-D) • B'.P - B.P) *ᵥ a +
          ((1-D) • B'.Q - B.Q) *ᵥ t) := by
  simp only [act, sub_zero, one_smul, sub_mulVec, smul_mulVec, mulVec_sub, smul_add]
  abel
end
end Erdos366.Chain

