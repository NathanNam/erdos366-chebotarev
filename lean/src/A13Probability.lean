import Mathlib.MeasureTheory.Measure.Prokhorov

namespace Erdos366.Prices.Laws
open MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X J : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] in
/-- Represent finite convex weights by a probability measure on the
underlying sample space. The index set and the sample space may differ. -/
theorem atomic_mix {Z : Type*} (g : Z → X) (s : Finset Z) (w : Z → ℝ)
    (hw : ∀ z ∈ s, 0 ≤ w z) (hs : ∑ z ∈ s, w z = 1) :
    ∃ μ : ProbabilityMeasure X, ∀ p : X → ℝ,
      (∫ x, p x ∂(μ : Measure X)) = ∑ z ∈ s, w z * p (g z) := by
  let m (z : Z) := ENNReal.ofReal (w z) • Measure.dirac (g z)
  have hp : IsProbabilityMeasure (∑ z ∈ s, m z) := by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [m, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw, hs, ENNReal.ofReal_one]
  refine ⟨⟨_,hp⟩,fun p => ?_⟩
  have hint (z : Z) : Integrable p (m z) :=
    (integrable_dirac (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, p x ∂(∑ z ∈ s, m z)) = _
  rw [integral_finsetSum_measure (fun z _ => hint z)]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold m
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw z hz), smul_eq_mul]

/-- Each expected-cost inequality cuts out a closed subset in the weak
topology. It suffices to satisfy every finite list with finite mixtures. -/
theorem probability_of_finite (f : J → X → ℝ) (hc : ∀ i, Continuous (f i))
    (h : ∀ t : Finset J, ∃ (s : Finset X) (w : X → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧
      (∑ x ∈ s, w x) = 1 ∧ ∀ i ∈ t, (∑ x ∈ s, w x * f i x) ≤ 0) :
    ∃ μ : ProbabilityMeasure X, ∀ i, (∫ x, f i x ∂(μ : Measure X)) ≤ 0 := by
  let C (i : J) := {μ : ProbabilityMeasure X | (∫ x, f i x ∂(μ : Measure X)) ≤ 0}
  have hC (i : J) : IsClosed (C i) := isClosed_le
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨f i,hc i⟩ : ContinuousMap X ℝ)) continuous_const
  have ht (t : Finset J) : (⋂ i ∈ t, C i).Nonempty := by
    obtain ⟨s,w,hw,hs,hi⟩ := h t
    obtain ⟨μ,hμ⟩ := atomic_mix (id : X → X) s w hw hs
    refine ⟨μ,Set.mem_iInter₂.mpr fun i hit => ?_⟩
    exact (hμ (f i)).trans_le (hi i hit)
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hC ht
  refine ⟨μ,?_⟩
  change ∀ i, μ ∈ C i
  exact Set.mem_iInter.mp hμ

end
end Erdos366.Prices.Laws
