import H57Uniform
import H57Grid
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]

def eCoeff (g : MvPolynomial n ℂ) (k : n →₀ ℕ) : ℂ :=
  (eTrunc g ((∑ i, k i)+1)).coeff k

theorem power_vanish (g : MvPolynomial n ℂ) (hg : constantCoeff g = 0) (m : ℕ)
    (k : n →₀ ℕ) (hk : ∑ i, k i < m) : (g^m).coeff k = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,d⟩ h
    have had : a + d = k := Finset.mem_antidiagonal.mp h
    by_cases hd : d = 0
    · simp only [hd, ← constantCoeff_eq, hg, mul_zero]
    have hp : 0 < ∑ i, d i := by
      apply Nat.pos_of_ne_zero
      intro h0
      exact hd (Finsupp.ext (fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun j => d j) (fun _ _ => Nat.zero_le _)).mp h0 i (Finset.mem_univ i)))
    rw [← had] at hk
    simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hk
    exact mul_eq_zero_of_left (ih a (by omega)) _

theorem coeff_stable (g : MvPolynomial n ℂ) (hg : constantCoeff g = 0) (k : n →₀ ℕ)
    (N : ℕ) (hN : ∑ i, k i < N) : (eTrunc g N).coeff k = eCoeff g k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show (∑ i, k i) + 1 ≤ N from hN)
  rw [eCoeff,eTrunc,eTrunc,coeff_sum,coeff_sum,Finset.sum_range_add]
  refine add_eq_left.mpr ?_
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul,power_vanish g hg _ k (by omega),mul_zero]

omit [DecidableEq n] in
theorem eCoeff_zero (g : MvPolynomial n ℂ) : eCoeff g 0 = 1 := by
  simp [eCoeff,eTrunc]

/-- A multivariate Cauchy estimate obtained from finite grid inequalities
and a limit in the sup norm. Radii may vanish. -/
theorem exp_coeff_bound (g : MvPolynomial n ℂ) (hg : constantCoeff g = 0)
    (k : n →₀ ℕ) (r : n → ℝ) (hr : ∀ i, 0 ≤ r i) {M : ℝ}
    (hM : ∀ z : n → ℂ, (∀ i, ‖z i‖ = r i) → ‖Complex.exp (eval z g)‖ ≤ M) :
    ‖eCoeff g k‖ * (∏ i, r i ^ k i) ≤ M := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N,hu,hN⟩ := ((trunc_uniform g r hε).and
    (Filter.eventually_gt_atTop (∑ i, k i))).exists
  rw [← coeff_stable g hg k N hN]
  apply grid_bound _ _ _ hr
  intro z hz
  rw [← sub_add_cancel (eval z (eTrunc g N)) (Complex.exp (eval z g)),add_comm M]
  exact (norm_add_le _ _).trans (add_le_add (hu z hz).le (hM z hz))

end
end Erdos366.Hermite
