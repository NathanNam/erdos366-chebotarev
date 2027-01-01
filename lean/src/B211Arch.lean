import C211Tail

namespace Erdos366.Prices.Other

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Cut
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K X ν I : Type} [Field K]

theorem unit_eval (σ : K →+* ℂ) (P : MvPolynomial ν K)
    (z : ν → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    ‖MvPolynomial.eval₂ σ z P‖ ≤ ∑ d ∈ P.support, ‖σ (P.coeff d)‖ := by
  rw [MvPolynomial.eval₂_eq]
  apply (norm_sum_le _ _).trans
  simp [norm_prod, hz]

/-- A fixed log bound on the unit torus, uniform over the finitely many
presentations and all complex embeddings. No compactness argument is needed. -/
theorem common_unit [NumberField K] [Fintype X] [Finite I]
    (S : I → X → MvPolynomial ν K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : I) (σ : K →+* ℂ) (z : ν → ℂ),
      (∀ a, ‖z a‖ = 1) → (∑ x, ‖MvPolynomial.eval₂ σ z (S j x)‖ ^ 2) ≤ Real.exp (2*M) := by
  let := Fintype.ofFinite I
  let B (j : I) (σ : K →+* ℂ) :=
    ∑ x, (∑ d ∈ (S j x).support, ‖σ ((S j x).coeff d)‖) ^ 2
  have hb (j : I) (σ : K →+* ℂ) : 0 ≤ B j σ :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let U := ∑ j, ∑ σ, B j σ
  have hu : 0 ≤ U := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun σ _ => hb j σ
  refine ⟨Real.log (U+1)/2, div_nonneg (Real.log_nonneg (by linarith only [hu])) zero_le_two,
    fun j σ z hz => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log (by positivity)]
  calc
    _ ≤ B j σ := Finset.sum_le_sum fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (unit_eval σ (S j x) z hz) 2
    _ ≤ ∑ τ, B j τ := Finset.single_le_sum (fun τ _ => hb j τ) (Finset.mem_univ σ)
    _ ≤ U := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun τ _ => hb i τ) (Finset.mem_univ j)
    _ ≤ U + 1 := le_add_of_nonneg_right zero_le_one

/-- Prices, lines 1561–1569, at every infinite place. The coefficient set
can be chosen at a different place and the presentation can have denominators. -/
theorem common_arch [NumberField K] [Fintype X] [Finite I]
    (S : I → X → MvPolynomial (Option ν) K) (D : ℕ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ j (σ : K →+* ℂ) (n : ℕ) (d : ν →₀ ℕ) (B : Finset ℕ),
      B ⊆ Finset.range (n * D + 1) →
      Real.sqrt (∑ x, ‖σ (correction (S j) n d B x)‖ ^ 2) ≤ Real.exp (n*F) := by
  obtain ⟨M,hM,hf⟩ := common_unit S
  have hD : 1 ≤ 1 + (D : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg D)
  refine ⟨Real.log (1 + D : ℝ) + M, add_nonneg (Real.log_nonneg hD) hM,
    fun j σ n d B hB => ?_⟩
  have hc : B.card ≤ n * D + 1 := (Finset.card_le_card hB).trans_eq (Finset.card_range _)
  have hp : (B.card : ℝ) ≤ Real.exp (n * Real.log (1 + D : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    refine le_trans ?_ (one_add_mul_le_pow (a := (D:ℝ)) (by linarith only [hD]) n)
    rw [add_comm]
    exact_mod_cast hc
  rw [mul_add, Real.exp_add]
  exact (norm_sum σ B (fun b => coeff (tpow (S j) n) (extend d b)) (n*M)
    (fun b _ => frob_power (S j) σ (hf j σ) n (extend d b))).trans
      (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)

end
end Erdos366.Prices.Other
