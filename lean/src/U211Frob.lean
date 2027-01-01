import U211FrobCoeff

/-!
The evaluation, tensor-product and coefficient arguments adapt
OAI/NumberTheory/Beal/Gauss/Arch.lean, lines 86–132, to the squared
Frobenius norm. This is the archimedean estimate in Prices 1542–1546.
-/
namespace Erdos366.Prices.Torus
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Transcendence.Tensor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K ν X : Type} [Field K] [Fintype X]

theorem frob_mult {J : Type} [Fintype J] [DecidableEq J] (σ : K →+* ℂ)
    (z : ν → ℂ) (P : J → X → MvPolynomial ν K) :
    (∑ x, ‖MvPolynomial.eval₂Hom σ z (tpi P x)‖ ^ 2) =
      ∏ j, ∑ x, ‖MvPolynomial.eval₂Hom σ z (P j x)‖ ^ 2 := by
  rw [Fintype.prod_sum]
  simp [tpi, norm_prod, Finset.prod_pow]

theorem frob_tensor (σ : K →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν K) (n : ℕ) :
    (∑ x, ‖MvPolynomial.eval₂Hom σ z (tpow P n x)‖ ^ 2) =
      (∑ x, ‖MvPolynomial.eval₂Hom σ z (P x)‖ ^ 2) ^ n := by
  rw [tpow, frob_mult]
  simp

/-- Squared Frobenius coefficient estimate on circles of prescribed radii. -/
theorem frob_cauchy (P : X → MvPolynomial ν K) (σ : K →+* ℂ) (r : ν → ℝ) {C : ℝ}
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      (∑ x, ‖MvPolynomial.eval₂ σ z (P x)‖ ^ 2) ≤ C) (d : ν →₀ ℕ) :
    Real.exp (wt d r) ^ 2 * (∑ x, ‖σ (coeff P d x)‖ ^ 2) ≤ C := by
  classical
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply frob_cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  change _ = ‖MvPolynomial.eval₂Hom σ z (P x)‖ ^ 2
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl

/-- Power estimate on arbitrary circles. No loss depending on the
number of entries, variables, or monomials. -/
theorem frob_power_shifted (P : X → MvPolynomial ν K) (σ : K →+* ℂ) (r : ν → ℝ)
    {M : ℝ} (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      (∑ x, ‖MvPolynomial.eval₂ σ z (P x)‖ ^ 2) ≤ Real.exp (2*M))
    (n : ℕ) (d : ν →₀ ℕ) :
    (∑ x : Fin n → X, ‖σ (coeff (tpow P n) d x)‖ ^ 2) ≤
      Real.exp (2*(n*M - wt d r)) := by
  rw [mul_sub, Real.exp_sub, le_div_iff₀' (Real.exp_pos _), two_mul (wt d r),
    Real.exp_add, ← sq]
  apply frob_cauchy
  intro z hz
  change (∑ x, ‖MvPolynomial.eval₂Hom σ z (tpow P n x)‖ ^ 2) ≤ _
  rw [frob_tensor, mul_left_comm 2, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (h z hz) n

/-- Unit-circle consequence used for the last assertion of Prices 2.11. -/
theorem frob_power (P : X → MvPolynomial ν K) (σ : K →+* ℂ)
    {M : ℝ} (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      (∑ x, ‖MvPolynomial.eval₂ σ z (P x)‖ ^ 2) ≤ Real.exp (2*M))
    (n : ℕ) (d : ν →₀ ℕ) :
    (∑ x : Fin n → X, ‖σ (coeff (tpow P n) d x)‖ ^ 2) ≤ Real.exp (2*(n*M)) := by
  have h0 := frob_power_shifted P σ 0 (M := M)
    (fun z hz => h z (by simpa using hz)) n d
  simpa using h0

end
end Erdos366.Prices.Torus
