import H57GridProject
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MvPolynomial

variable {n : Type} [Fintype n] [DecidableEq n]

theorem grid_norm_bound (P : MvPolynomial n ℂ) (k : n →₀ ℕ) (r : n → ℝ)
    (hr : ∀ i, 0 ≤ r i) {M : ℝ}
    (hm : ∀ z : n → ℂ, (∀ i, ‖z i‖ = r i) → ‖eval z P‖ ≤ M)
    {d : ℕ} (hd : 0 < d) (hk : ∀ i, k i < d)
    (hP : ∀ m ∈ P.support, ∀ i, m i < d) :
    ‖P.coeff k‖ * (∏ i, r i ^ k i) ≤ M := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hz : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hu := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hd.ne'
  have hg (a : n → Fin d) (i : n) : ‖gridPoint r ζ a i‖ = r i := by
    rw [gridPoint,norm_mul,Complex.norm_of_nonneg (hr i),norm_pow,hu,one_pow,mul_one]
  have h : ‖∑ a : n → Fin d, eval (gridPoint r ζ a) P / gridWave ζ k a‖ ≤
      ∑ _a : n → Fin d, M := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro a _
    rw [norm_div,gridWave_unit hz hd,div_one]
    exact hm _ (hg a)
  rw [grid_project P k r hz hd hk hP,norm_mul,Complex.norm_natCast,
    norm_mul,norm_prod,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hp : (∏ i, ‖(r i : ℂ) ^ k i‖) = ∏ i, r i ^ k i :=
    Finset.prod_congr rfl fun i _ => by rw [norm_pow,Complex.norm_of_nonneg (hr i)]
  rw [hp] at h
  have : Nonempty (n → Fin d) := ⟨fun _ => ⟨0,hd⟩⟩
  exact (mul_le_mul_iff_right₀ (show 0 < (Fintype.card (n → Fin d) : ℝ) by
    exact_mod_cast Fintype.card_pos)).mp h

/-- Finite-grid Cauchy bound, valid even with degenerate radii. -/
theorem grid_bound (P : MvPolynomial n ℂ) (k : n →₀ ℕ) (r : n → ℝ)
    (hr : ∀ i, 0 ≤ r i) {M : ℝ}
    (hm : ∀ z : n → ℂ, (∀ i, ‖z i‖ = r i) → ‖MvPolynomial.eval z P‖ ≤ M) :
    ‖P.coeff k‖ * (∏ i, r i ^ k i) ≤ M := by
  let s := insert k P.support
  let d := s.sup (fun m => Finset.univ.sup (fun i => m i)) + 1
  have hs (m : n →₀ ℕ) (h : m ∈ s) (i : n) : m i < d := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := fun j => m j) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun t => Finset.univ.sup (fun j => t j)) h)
  exact grid_norm_bound P k r hr hm (Nat.succ_pos _) (hs k (Finset.mem_insert_self _ _))
    (fun m hm' => hs m (Finset.mem_insert_of_mem hm'))

end
end Erdos366.Hermite
