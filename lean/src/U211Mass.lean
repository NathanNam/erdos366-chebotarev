import U211Match

namespace Erdos366.Prices.Torus
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Windows 2158–2197. We use normalized masses μ = m/λ. They need not
sum to one and the index type is allowed to be empty. -/
theorem aggregate {ν ι : Type} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (u : ι → ν → ℝ) {C : ℝ} (hC : (∑ j, μ j) ≤ C) (b : (ν → ℝ) → ℝ)
    {n : ℕ} {E : ℝ} {d : ν →₀ ℕ}
    (hx : ∀ y : ν → ℝ, -(wt d y) ≤ n * (b y + 2 * E)) (M : ℝ) :
    n * M - wt d (∑ j, μ j • u j) ≤
      n * ((M + ∑ j, μ j * b (u j)) + 2 * (C * |E|)) := by
  have h : ∀ j, -(μ j * wt d (u j)) ≤ n * (μ j * b (u j) + μ j * (2 * |E|)) := by
    intro j
    have hk := (hx (u j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_abs_self E) zero_le_two)) (Nat.cast_nonneg n))
    have hj := mul_le_mul_of_nonneg_left hk (hμ j)
    linarith only [hj]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at ht
  have hcap := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2 * |E| by positivity)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  linarith only [ht, mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg n)]

end
end Erdos366.Prices.Torus
