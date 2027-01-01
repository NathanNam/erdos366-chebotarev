import U211Shift
import U211Integers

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
open NumberField
local notation "Qbar" => AlgebraicClosure ℚ
variable {K ν X : Type} [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {H : Family ν Qbar} {L : Layout Plane X} {t : ℝ}
variable {F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}

theorem square_exp {a M : ℝ} (ha : 0 ≤ a) (h : Real.sqrt a ≤ Real.exp M) :
    a ≤ Real.exp (2 * M) := by
  rw [two_mul, Real.exp_add, ← sq, ← Real.sq_sqrt ha]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- Prices 2.11, unit tori. The Frobenius estimate is uniform in the
embeddings, the conclusion holds for every real price vector. -/
theorem unit_circles (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ)
    (ht : 0 < t) (h : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hF : ∀ v q, IsGauss q.price (F v q))
    (i : K →+* Qbar) (L : Layout Plane X) {P : X → MvPolynomial ν (𝓞 K)}
    (hP : P ≠ 0) (w : ν → ℝ) {M : ℝ}
    (hf : ∀ (σ : K →+* ℂ) (z : ν → ℂ), (∀ j, ‖z j‖ = 1) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ (σ.comp (algebraMap (𝓞 K) K)) z (P x)‖ ^ 2) ≤
        Real.exp M) :
    LossBound ρ ht (polyLoss H F L (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) ∘ P) w) M := by
  let μ : ∀ _ : K →+* ℂ, Empty → ℝ := fun _ j => nomatch j
  let u : ∀ _ : K →+* ℂ, Empty → ν → ℝ := fun _ j => nomatch j
  have hs : onCircles (fromIntegers P) (fun σ => ∑ j, μ σ j • u σ j) (fun _ => M) := by
    intro σ z hz
    simp only [fromIntegers_eval]
    exact square_exp (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hf σ z (by simpa using hz))
  have h' := finite_shifts (I := fun _ => Empty) hi hd hb ht h hF i L
    (fromIntegers_ne hP) (fromIntegers_integral P) w μ u (fun _ j => nomatch j) hs
  have he : listCost H L (MvPolynomial.map i ∘ fromIntegers P) w μ u (fun _ => M) = M := by
    simpa [listCost] using average_const K M
  rw [he, fromIntegers_map] at h'
  exact h'


end
end Erdos366.Prices.Torus
