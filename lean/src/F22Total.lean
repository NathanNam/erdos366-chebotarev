import F22Integral
import F22Limit

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A : Type} [Field A] [CharZero A] {v : FinPlace ℚ} {t : ℝ}
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}

variable [Algebra.IsAlgebraic ℚ A]

theorem first_bound (hi : ImageLaws ρ) (hd : Dominates G ρ) (hb : Budget G ρ)
    (T : Test A) :
    (∑' v, ∫⁻ q, firstLoss G ρ T v q ∂(ρ v : Measure (LocalPair A v 1))) ≤
      ENNReal.ofReal (hInfinity T) ∧
    ∀ v, ∀ᵐ q ∂(ρ v : Measure (LocalPair A v 1)), firstLoss G ρ T v q < ⊤ :=
  limit_budget (fun v => (ρ v : Measure (LocalPair A v 1)))
    (fun v n => rateAt G ρ T v (stepSize n))
    (fun v n => rate_measurable G ρ T v (step_pos n))
    (rates_increasing hd T) ENNReal.ofReal_lt_top
    (fun n => finite_budget hi hd hb T (step_pos n))

theorem real_first_bound (hi : ImageLaws ρ) (hd : Dominates G ρ) (hb : Budget G ρ)
    (T : Test A) :
    (∀ v, Integrable (fun q => (firstLoss G ρ T v q).toReal)
      (ρ v : Measure (LocalPair A v 1))) ∧
    Summable (fun v => ∫ q, (firstLoss G ρ T v q).toReal ∂(ρ v : Measure (LocalPair A v 1))) ∧
    (∑' v, ∫ q, (firstLoss G ρ T v q).toReal ∂(ρ v : Measure (LocalPair A v 1))) ≤
      hInfinity T := by
  obtain ⟨hs,hf⟩ := first_bound hi hd hb T
  have hn := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  have hne := ENNReal.ne_top_of_tsum_ne_top hn
  have hm (v : FinPlace ℚ) := (first_measurable G ρ T v).aemeasurable
    (μ := (ρ v : Measure (LocalPair A v 1)))
  refine ⟨fun v => integrable_toReal_of_lintegral_ne_top (hm v) (hne v),?_⟩
  simp only [integral_toReal (hm _) (hf _)]
  have hsum := ENNReal.summable_toReal hn
  refine ⟨hsum,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (height_nn hi hd hb T)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
  exact (tsum_congr (fun v => ENNReal.ofReal_toReal (hne v))).trans_le hs

end
end Erdos366.Prices.Laws
