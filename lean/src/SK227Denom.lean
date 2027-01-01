import SK210Trial

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

/-- The product of the squared archimedean sizes is the square of the
nonzero integer norm. Applying log t ≤ t - 1 termwise then bounds the mean. -/
theorem denom227 {K : Type} [Field K] [NumberField K] (d : 𝓞 K) (hd : d ≠ 0) :
    (1 : ℝ) ≤ 𝔼 τ : K →+* ℂ, ‖τ d‖ ^ 2 := by
  have hprod : 1 ≤ ∏ τ : K →+* ℂ, ‖τ d‖ := by
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun τ : K →+* ℂ => ‖τ d‖)
        (fun σ => ‖σ d‖) (fun _ => rfl),
      ← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int,
      map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hd)
  have hp (τ : K →+* ℂ) : 0 < ‖τ d‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr
      (fun h => hd (Subtype.ext h)))) _
  have h : 0 ≤ Real.log (∏ τ : K →+* ℂ, ‖τ d‖ ^ 2) := by
    rw [Finset.prod_pow]
    exact Real.log_nonneg (one_le_pow₀ hprod)
  rw [Real.log_prod (fun τ _ => (hp τ).ne')] at h
  have hs := h.trans (Finset.sum_le_sum (fun τ _ => Real.log_le_sub_one_of_pos (hp τ)))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity), one_mul]
  exact sub_nonneg.mp hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.denom227
