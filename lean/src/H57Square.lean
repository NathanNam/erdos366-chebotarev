import H57SquareIdentity
namespace Erdos366.Hermite
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The exact maximum in Spectral 4132. Scaling by r gives r²Q.
The maximizing point is r times the conjugate of the solution. -/
theorem gaussian_max (W : n → ℂ) (B : Matrix n n ℂ) (hs : B.IsSymm)
    (hn : ‖B‖ < 1) (r : ℝ) :
    IsGreatest (Set.range fun X : n → ℂ =>
      -(∑ i, ‖X i‖ ^ 2) + (2 * (r : ℂ) * (X ⬝ᵥ W) - X ⬝ᵥ B *ᵥ X).re)
      (r^2 * Q B W) := by
  obtain ⟨v,hv⟩ := (solution hn W).exists
  constructor
  · refine ⟨(r : ℂ) • star v, ?_⟩
    simpa using complete_square W v 0 B hs hn hv r
  rintro _ ⟨X,rfl⟩
  let δ := X - (r : ℂ) • star v
  have h := complete_square W v δ B hs hn hv r
  dsimp only at h ⊢
  rw [show (r : ℂ) • star v + δ = X from add_sub_cancel _ _] at h
  rw [h]
  have hsum : 0 ≤ ∑ i, ‖δ i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc := (Complex.abs_re_le_norm _).trans ((bilinear_estimate B δ).trans
    ((mul_le_mul_of_nonneg_right hn.le hsum).trans_eq (one_mul _)))
  linarith only [(abs_le.mp hc).1]

/-- The exponential estimate at Spectral 4146–4149, before restricting
the radii to square roots of the coefficient indices. -/
theorem gaussian_bound (W X : n → ℂ) (B : Matrix n n ℂ) (hs : B.IsSymm)
    (hn : ‖B‖ < 1) (b : ℕ) :
    ‖Complex.exp ((Real.sqrt b : ℂ) * (X ⬝ᵥ W) - (X ⬝ᵥ (B *ᵥ X)) / 2)‖ ≤
      Real.exp (((b : ℝ) * Q B W + ∑ i, ‖X i‖^2)/2) := by
  have h := (gaussian_max W B hs hn (Real.sqrt b)).2 (Set.mem_range_self X)
  rw [Real.sq_sqrt (Nat.cast_nonneg b), mul_assoc (2 : ℂ), two_mul,
    Complex.sub_re, Complex.add_re] at h
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.sub_re, Complex.div_ofNat_re]
  linarith only [h]
end
end Erdos366.Hermite

