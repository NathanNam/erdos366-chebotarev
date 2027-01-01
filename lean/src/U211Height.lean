import U211Frob
import U211Average
import U211Mass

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
variable {A K ν X : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
variable [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A} {H : Family ν A}
variable {L : Layout Plane X} {P : X → MvPolynomial ν K} {t : ℝ}

variable {I : (K →+* ℂ) → Type} [∀ σ, Fintype (I σ)]

/-- Contribution from the complex embeddings, allowing a separate
log-radius vector and a different Frobenius bound at each embedding. -/
def listCost (H : Family ν A) (L : Layout Plane X) (U : X → MvPolynomial ν A)
    (w : ν → ℝ) (μ : ∀ σ, I σ → ℝ) (u : ∀ σ, I σ → ν → ℝ) (M : (K →+* ℂ) → ℝ) : ℝ :=
  (Module.finrank ℚ K : ℝ)⁻¹ * ∑ σ : K →+* ℂ,
    (M σ + ∑ j, μ σ j * (polyValue H L U (w + u σ j) - polyValue H L U w))

def onCircles (P : X → MvPolynomial ν K)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) : Prop :=
  ∀ (σ : K →+* ℂ) (z : ν → ℂ), (∀ j, ‖z j‖ = Real.exp (r σ j)) →
    (∑ x, ‖MvPolynomial.eval₂ σ z (P x)‖ ^ 2) ≤ Real.exp (2 * M σ)

omit [Finite ν] in
theorem coefficient_height (i : K →+* A) (L : Layout Plane X)
    (hint : ∀ x d, IsIntegral ℤ ((P x).coeff d))
    (H : Family ν A) (w : ν → ℝ) (μ : ∀ σ, I σ → ℝ) (u : ∀ σ, I σ → ν → ℝ)
    (hμ : ∀ σ j, 0 ≤ μ σ j)
    {C : ℝ} (hc : ∀ σ, (∑ j, μ σ j) ≤ C) {M : (K →+* ℂ) → ℝ}
    (hf : onCircles P (fun σ => ∑ j, μ σ j • u σ j) M) (n : ℕ) (d : ν →₀ ℕ) (hne : coeff (tpow P n) d ≠ 0)
    (E : ℝ)
    (hshift : ∀ u : ν → ℝ, -(wt d u) ≤ n *
      (polyValue H L (MvPolynomial.map i ∘ P) (w + u) -
        polyValue H L (MvPolynomial.map i ∘ P) w + 2 * E)) :
    hInfinity (liftTest i ⟨Fin n → X, inferInstance, L.pow n, coeff (tpow P n) d,
      hne, integral_power P hint n d⟩) ≤
        n * (listCost H L (MvPolynomial.map i ∘ P) w μ u M + 2 * (C * |E|)) := by
  unfold listCost
  rw [← average_affine]
  refine height_average i _ _ ?_
  intro σ
  change (∑ᶠ x, ‖σ (coeff (tpow P n) d x)‖ ^ 2) ≤ _
  rw [finsum_eq_sum_of_fintype]
  refine (frob_power_shifted P σ _ (hf σ) n d).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (aggregate (μ σ) (hμ σ) (u σ) (hc σ)
    (fun y => polyValue H L (MvPolynomial.map i ∘ P) (w + y) -
      polyValue H L (MvPolynomial.map i ∘ P) w) hshift (M σ)) zero_le_two

end
end Erdos366.Prices.Torus
