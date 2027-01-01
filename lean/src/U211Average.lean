import I25End
import U211Integers

namespace Erdos366.Prices.Torus
open Erdos366.Prices.Laws
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [NumberField K] [Field A]

/-- A uniform bound has the same normalized average over complex embeddings. -/
theorem average_const (K : Type) [Field K] [NumberField K] (M : ℝ) :
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ _ : K →+* ℂ, M = M := by
  have h : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

theorem average_affine (n : ℕ) (f : (K →+* ℂ) → ℝ) (ε : ℝ) :
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ σ : K →+* ℂ, ((n:ℝ) * (f σ + ε)) =
      n * ((Module.finrank ℚ K : ℝ)⁻¹ * (∑ σ : K →+* ℂ, f σ) + ε) := by
  rw [← Finset.mul_sum, mul_left_comm, Finset.sum_add_distrib, mul_add, average_const]

/-- Embedding-specific squared Frobenius bounds give a height bound for
the same integral test over the algebraic closure. Nonvanishing keeps
the arguments of the logarithms positive, including for negative upper bounds. -/
theorem height_average [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) (T : Test K) (b : (K →+* ℂ) → ℝ)
    (h : ∀ σ : K →+* ℂ, (∑ᶠ x, ‖σ (T.entries x)‖^2) ≤ Real.exp (2 * b σ)) :
    hInfinity (liftTest i T) ≤ (Module.finrank ℚ K : ℝ)⁻¹ * ∑ σ : K →+* ℂ, b σ := by
  rw [height_formula]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
  intro σ _
  have hp : 0 < ∑ᶠ x, ‖σ (T.entries x)‖ ^ 2 := by
    let := Fintype.ofFinite T.index
    rw [finsum_eq_sum_of_fintype]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (T.map_ne σ)
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x, ?_⟩
    exact pow_pos (norm_pos_iff.mpr hx) _
  rw [Real.log_sqrt hp.le, div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm (b σ)]
  exact (Real.log_le_log hp (h σ)).trans_eq (Real.log_exp _)

end
end Erdos366.Prices.Torus
