import B211Assemble

namespace Erdos366.Prices.LocalCost
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws Erdos366.Prices.Torus
open Filter MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false

local notation "Qbar" => AlgebraicClosure ℚ

/-- Each prime loss on an integral polynomial is integrable and almost surely
nonnegative. The unit torus suffices to establish integrability, independently
of the deformed estimates and the chosen truncation. -/
theorem regular {K X ν : Type} [Field K] [NumberField K] [Fintype X] [Finite ν]
    {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
    {H : Family ν Qbar} {t : ℝ} {F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
    (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ) (ht : 0 < t)
    (h : IsGauss (planar G (trivAV_ultra Qbar)) H) (hF : ∀ v q, IsGauss q.price (F v q))
    (i : K →+* Qbar) (L : Layout Plane X) {T : X → MvPolynomial ν K}
    (hT : T ≠ 0) (hint : ∀ x d, IsIntegral ℤ ((T x).coeff d)) (w : ν → ℝ) :
    let f := polyLoss H F L (MvPolynomial.map i ∘ T) w
    (∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t))) ∧
    (∀ v, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)), 0 ≤ f v q) := by
  obtain ⟨M,_,hu⟩ := Other.common_unit (fun _ : Unit => T)
  let μ : ∀ _ : K →+* ℂ, Empty → ℝ := fun _ j => nomatch j
  let u : ∀ _ : K →+* ℂ, Empty → ν → ℝ := fun _ j => nomatch j
  have hs : onCircles T (fun σ => ∑ j, μ σ j • u σ j) (fun _ => M) := by
    intro σ z hz
    exact hu () σ z (by simpa using hz)
  refine ⟨(finite_shifts (I := fun _ => Empty) hi hd hb ht h hF i L hT hint w μ u
    (fun _ j => nomatch j) hs).1, fun v => ?_⟩
  have hsupp : ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)),
      q ∈ (induced ρ ht v : Measure (LocalPair Qbar v t)).support :=
    ae_iff.mpr ((hi v).2 t ht).1
  exact hsupp.mono fun q hq => sub_nonneg.mpr (polynomial_dom hi hd ht hq h (hF v q) L
    (map_ne_zero i i.injective hT) (map_integral i T hint) w)

end
end Erdos366.Prices.LocalCost
