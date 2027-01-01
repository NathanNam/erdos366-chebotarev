import H57Penalty
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Basic

namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Real

variable {n : Type} [Fintype n] [DecidableEq n]
variable (b : ℕ) (hb : 2 ≤ b) (q : ℝ) (a : (n → Fin (b^2)) → ℂ)
variable (ha : ∀ k, ‖a k‖ ≤ exp q * (exp 1 * (b : ℝ)) ^ Fintype.card n)

include hb ha

/-- Aggregation in Spectral 4159–4160, before taking logarithms. -/
theorem frob_exp_bound :
    √(∑ k, ‖a k‖^2) ≤ exp (q + Fintype.card n * (1 + 2 * log b)) := by
  have hb' : 0 < (b : ℝ) := by
    exact_mod_cast (show 0 < b from lt_of_lt_of_le (by norm_num) hb)
  let D := exp q * (exp 1 * (b : ℝ)) ^ Fintype.card n
  have h : exp (q + Fintype.card n * (1 + 2 * log b)) = (b : ℝ)^Fintype.card n * D := by
    unfold D
    rw [exp_add, exp_nat_mul, exp_add, two_mul, exp_add, exp_log hb', mul_pow,
      mul_pow, mul_pow]
    ring
  rw [h, sqrt_le_iff, mul_pow, pow_right_comm (b : ℝ)]
  refine ⟨by unfold D; positivity, ?_⟩
  have he := Finset.sum_le_card_nsmul Finset.univ (fun k => ‖a k‖^2) (D^2)
    (fun k _ => (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (ha k))).mpr (ha k))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_pow] at he
  exact he

/-- The prescribed Hermite array has a nonvanishing constant entry. -/
theorem frob_bound (hne : ∃ k, a k ≠ 0) :
    log (√(∑ k, ‖a k‖^2)) ≤ q + Fintype.card n * (1 + 2 * log b) := by
  obtain ⟨k,hk⟩ := hne
  have hp : 0 < ∑ j, ‖a j‖^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨k, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  exact (log_le_iff_le_exp (sqrt_pos_of_pos hp)).mpr (frob_exp_bound b hb q a ha)

end
end Erdos366.Hermite
