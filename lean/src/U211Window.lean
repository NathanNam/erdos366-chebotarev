import U211Places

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
open scoped ComplexConjugate
local notation "Qbar" => AlgebraicClosure ℚ
variable {K ν X : Type} [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {H : Family ν Qbar} {L : Layout Plane X} {t : ℝ}
variable {F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {I : InfinitePlace K → Type} [∀ v, Fintype (I v)]

omit [Finite ν] in
theorem place_cost (ht : 0 < t) (H : Family ν Qbar) (L : Layout Plane X)
    (U : X → MvPolynomial ν Qbar) (w : ν → ℝ)
    (m : ∀ v, I v → ℝ) (u : ∀ v, I v → ν → ℝ) (M : InfinitePlace K → ℝ) :
    t * listCost (I := fun σ => I (InfinitePlace.mk σ)) H L U w
      (fun σ j => m (InfinitePlace.mk σ) j / t) (fun σ => u (InfinitePlace.mk σ))
      (fun σ => M (InfinitePlace.mk σ)) =
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        (t * M v + ∑ j, m v j * (polyValue H L U (w + u v j) - polyValue H L U w)) := by
  rw [listCost, avg_places (fun v : InfinitePlace K => M v + ∑ j, m v j / t *
    (polyValue H L U (w + u v j) - polyValue H L U w)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_left_comm, mul_add, Finset.mul_sum]
  simp only [← mul_assoc t (_ / t), mul_div_cancel₀ _ ht.ne']

/-- Windows, Equation B:shift, on ordinary polynomial tensors. -/
theorem window_shift (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ)
    (ht : 0 < t) (h : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hF : ∀ v q, IsGauss q.price (F v q))
    (i : K →+* Qbar) (L : Layout Plane X) {P : X → MvPolynomial ν (𝓞 K)}
    (hP : P ≠ 0) (w : ν → ℝ)
    (m : ∀ v, I v → ℝ) (u : ∀ v, I v → ν → ℝ) (hm : ∀ v j, 0 ≤ m v j)
    {M : InfinitePlace K → ℝ}
    (hf : ∀ (v : InfinitePlace K) (z : ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, m v a • u v a) j)) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ (v.embedding.comp (algebraMap (𝓞 K) K)) z (P x)‖ ^ 2)
        ≤ Real.exp (M v)) :
    let U := MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) ∘ P
    let f := polyLoss H F L U w
    (∀ p, Integrable (f p) (induced ρ ht p : Measure (LocalPair Qbar p t))) ∧
      Summable (fun p => ∫ q, f p q ∂(induced ρ ht p : Measure (LocalPair Qbar p t))) ∧
      (∑' p, ∫ q, f p q ∂(induced ρ ht p : Measure (LocalPair Qbar p t))) ≤
        ∑ v : InfinitePlace K, (Place.inf v).weight *
          (t * M v + ∑ j, m v j * (polyValue H L U (w + u v j) - polyValue H L U w)) := by
  let r (v : InfinitePlace K) := t⁻¹ • ∑ a, m v a • u v a
  have hs := representative P r M hf
  have hu : onCircles (fromIntegers P)
      (fun σ => ∑ j, (m (InfinitePlace.mk σ) j / t) • u (InfinitePlace.mk σ) j)
      (fun σ => M (InfinitePlace.mk σ)) := by
    simp only [combine_radii]
    exact hs
  have hb' := finite_shifts (I := fun σ => I (InfinitePlace.mk σ)) hi hd hb ht h hF i L
    (fromIntegers_ne hP) (fromIntegers_integral P) w
    (fun σ j => m (InfinitePlace.mk σ) j / t) (fun σ => u (InfinitePlace.mk σ))
    (fun σ j => div_nonneg (hm _ j) ht.le) hu
  rw [fromIntegers_map, LossBound, place_cost ht] at hb'
  exact hb'


end
end Erdos366.Prices.Torus
