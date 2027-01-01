import U211Peak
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
variable {A ν X : Type} [Field A] [CharZero A] [Finite X]
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A} {H : Family ν A}
variable {L : Layout Plane X} {P : X → MvPolynomial ν A}
variable {v : FinPlace ℚ} {t : ℝ}

theorem supported_constant (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (ht : 0 < t) {q : LocalPair A v t}
    (hq : q ∈ (induced ρ ht v : Measure (LocalPair A v t)).support)
    (L : Layout Plane X) (U : X → A) (hu : U ≠ 0) (hint : ∀ x, IsIntegral ℤ (U x)) :
    q.price.real L U ≤ (planar G (trivAV_ultra A)).real L U := by
  rw [((hi v).2 t ht).2] at hq
  obtain ⟨a,ha,rfl⟩ := hq
  have h : (changeScale ht a).price.val L U ≤ (planar G (trivAV_ultra A)).val L U :=
    hd v a ha t ht L U hint
  rwa [FlexPrice.val_eq_real _ L hu, FlexPrice.val_eq_real _ L hu, WithBot.coe_le_coe] at h

/-- Prices 1278–1283. Every supported local pair is dominated at the
same weights. The coefficient used in the two maxima may differ. -/
theorem polynomial_dom (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (ht : 0 < t) {q : LocalPair A v t}
    (hq : q ∈ (induced ρ ht v : Measure (LocalPair A v t)).support)
    (h : IsGauss (planar G (trivAV_ultra A)) H) {F : Family ν A}
    (hF : IsGauss q.price F) (L : Layout Plane X) (hP : P ≠ 0)
    (hint : ∀ x d, IsIntegral ℤ ((P x).coeff d)) (w : ν → ℝ) :
    polyValue F L P w ≤ polyValue H L P w := by
  refine le_of_tendsto_of_tendsto' (hF.2.2.2.2.1 w L P hP)
    (h.2.2.2.2.1 w L P hP) fun n => ?_
  obtain ⟨d,hd',he⟩ := maximizer q.price L hP w n
  rw [he]
  refine le_trans ?_ (score_le (planar G (trivAV_ultra A)) L hP w hd')
  exact div_le_div_of_nonneg_right (sub_le_sub
    (supported_constant hi hd ht hq _ _ (mem_active.mp hd') (integral_power P hint n d)) le_rfl)
    (Nat.cast_nonneg n)

end
end Erdos366.Prices.Torus
