import A13Probability

namespace Erdos366.Prices.Laws
open MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Mix the pushforwards before choosing a test function. The same law
computes the weighted average for every continuous real observable. -/
theorem average_law {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {I : Type*} [Fintype I] (μ : ProbabilityMeasure X) (g : I → X → Y)
    (hg : ∀ i, Continuous (g i)) (w : I → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ ν : ProbabilityMeasure Y, ∀ f : Y → ℝ, Continuous f →
      (∫ y, f y ∂(ν : Measure Y)) = ∑ i, w i * ∫ x, f (g i x) ∂(μ : Measure X) := by
  let m (i : I) := ENNReal.ofReal (w i) • (μ.map (g i) : Measure Y)
  have hp : IsProbabilityMeasure (∑ i, m i) := by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [m, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), hs, ENNReal.ofReal_one]
  refine ⟨⟨_,hp⟩,fun f hf => ?_⟩
  have hint (i : I) : Integrable f (m i) :=
    (hf.integrable_of_hasCompactSupport (μ := (μ.map (g i) : Measure Y))
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  change (∫ y, f y ∂(∑ i, m i)) = _
  rw [integral_finsetSum_measure (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold m
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hn i), smul_eq_mul,
    ProbabilityMeasure.toMeasure_map,
    integral_map (hg i).measurable.aemeasurable hf.aestronglyMeasurable]

end
end Erdos366.Prices.Laws
