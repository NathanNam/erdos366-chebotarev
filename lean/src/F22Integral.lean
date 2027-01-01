import F22Rates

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

theorem pull_expected (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A)
    (T : Test A) (ht : 0 < t) (v : FinPlace ℚ) :
    expected G ρ T ht v =
      ∫ q, priceLoss G T q t ∂(ρ v : Measure (LocalPair A v 1)) := by
  rw [expected,induced,ProbabilityMeasure.toMeasure_map,integral_map
    (scale_cont ht).measurable.aemeasurable (gap_cont _ _).aestronglyMeasurable]
  simp only [priceLoss_eq G T _ ht]

theorem expected_nn (hi : ImageLaws ρ) (hd : Dominates G ρ)
    (T : Test A) (ht : 0 < t) (v : FinPlace ℚ) : 0 ≤ expected G ρ T ht v := by
  rw [pull_expected]
  apply integral_nonneg_of_ae
  filter_upwards [support_ae hi v] with q hq
  exact loss_nonneg hd T hq ht

variable [Algebra.IsAlgebraic ℚ A]

theorem pull_integrable (hb : Budget G ρ) (T : Test A) (ht : 0 < t) (v : FinPlace ℚ) :
    Integrable (fun q => priceLoss G T q t) (ρ v : Measure (LocalPair A v 1)) := by
  have h := (hb T t ht).1 v
  rw [induced, ProbabilityMeasure.toMeasure_map] at h
  simp only [priceLoss_eq G T _ ht]
  exact (integrable_map_measure (gap_cont G T).aestronglyMeasurable
    (scale_cont ht).measurable.aemeasurable).mp h

/-- Convert each extended integral before taking any infinite sum or limit. -/
theorem rate_integral (hi : ImageLaws ρ) (hd : Dominates G ρ) (hb : Budget G ρ)
    (T : Test A) (ht : 0 < t) (v : FinPlace ℚ) :
    (∫⁻ q, rateAt G ρ T v t q ∂(ρ v : Measure (LocalPair A v 1))) =
      ENNReal.ofReal (expected G ρ T ht v / t) := by
  rw [pull_expected, ← integral_div]
  rw [ofReal_integral_eq_lintegral_ofReal ((pull_integrable hb T ht v).div_const t)]
  · apply lintegral_congr_ae
    filter_upwards [support_ae hi v] with q hq
    exact Set.indicator_of_mem hq _
  · filter_upwards [support_ae hi v] with q hq
    exact div_nonneg (loss_nonneg hd T hq ht) ht.le

theorem finite_budget (hi : ImageLaws ρ) (hd : Dominates G ρ) (hb : Budget G ρ)
    (T : Test A) (ht : 0 < t) (s : Finset (FinPlace ℚ)) :
    (∑ v ∈ s, ∫⁻ q, rateAt G ρ T v t q ∂(ρ v : Measure (LocalPair A v 1))) ≤
      ENNReal.ofReal (hInfinity T) := by
  obtain ⟨_,hs,h⟩ := hb T t ht
  simp only [rate_integral hi hd hb T ht]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ =>
    div_nonneg (expected_nn hi hd T ht v) ht.le), ← Finset.sum_div]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ ht,mul_comm]
  exact (hs.sum_le_tsum s (fun v _ => expected_nn hi hd T ht v)).trans h

theorem height_nn (hi : ImageLaws ρ) (hd : Dominates G ρ) (hb : Budget G ρ)
    (T : Test A) : 0 ≤ hInfinity T := by
  have h := (hb T 1 one_pos).2.2
  rw [one_mul] at h
  exact (tsum_nonneg (expected_nn hi hd T one_pos)).trans h

end
end Erdos366.Prices.Laws
