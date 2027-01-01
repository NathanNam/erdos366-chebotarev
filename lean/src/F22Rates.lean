import F22Loss
import F22Right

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

/-- Use the original law throughout. This measurable version vanishes
off its support. Its values there play no role in any expectation. -/
def rateAt (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A) (T : Test A)
    (v : FinPlace ℚ) (t : ℝ) : LocalPair A v 1 → ℝ≥0∞ :=
  (ρ v : Measure (LocalPair A v 1)).support.indicator
    (fun q => ENNReal.ofReal (priceLoss G T q t / t))

def firstLoss (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A) (T : Test A)
    (v : FinPlace ℚ) (q : LocalPair A v 1) : ℝ≥0∞ :=
  ⨆ n, rateAt G ρ T v (stepSize n) q

theorem rate_measurable (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A)
    (T : Test A) (v : FinPlace ℚ) (ht : 0 < t) : Measurable (rateAt G ρ T v t) :=
  ((loss_cont G T ht).div_const t).measurable.ennreal_ofReal.indicator
    Measure.isClosed_support.measurableSet

theorem first_measurable (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A)
    (T : Test A) (v : FinPlace ℚ) : Measurable (firstLoss G ρ T v) :=
  Measurable.iSup (fun n => rate_measurable G ρ T v (step_pos n))

theorem rates_increasing (hd : Dominates G ρ) (T : Test A) (v : FinPlace ℚ) :
    Monotone (fun n => rateAt G ρ T v (stepSize n)) := by
  intro m n h q
  by_cases hq : q ∈ (ρ v : Measure (LocalPair A v 1)).support
  · simp only [rateAt, Set.indicator_of_mem hq]
    exact ENNReal.ofReal_le_ofReal
      ((loss_mono hd T hq).2 (step_pos n) (step_pos m) (step_anti h))
  · simp only [rateAt, Set.indicator_of_notMem hq, le_refl]

theorem first_limit (hd : Dominates G ρ) (T : Test A) {q : LocalPair A v 1}
    (hq : q ∈ (ρ v : Measure (LocalPair A v 1)).support) :
    Tendsto (fun t => ENNReal.ofReal (priceLoss G T q t / t)) (𝓝[>] (0 : ℝ))
      (𝓝 (firstLoss G ρ T v q)) := by
  simp only [firstLoss, rateAt, Set.indicator_of_mem hq]
  exact right_rate (loss_mono hd T hq).2

end
end Erdos366.Prices.Laws
