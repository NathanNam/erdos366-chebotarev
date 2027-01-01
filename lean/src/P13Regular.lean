import A13Probability
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support

namespace Erdos366.Prices.Laws
open MeasureTheory
noncomputable section
set_option autoImplicit false

/-- Choose a law with conull support while preserving all continuous
tests. No metrizability or countable basis of the sample space is used. -/
theorem regular_law {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X,
      (∀ f : X → ℝ, Continuous f →
        (∫ x, f x ∂(ν : Measure X)) = ∫ x, f x ∂(μ : Measure X)) ∧
      (ν : Measure X) ((ν : Measure X).support)ᶜ = 0 := by
  obtain ⟨ρ,hreg,hfin,he⟩ := Measure.exists_regular_eq_of_compactSpace (μ : Measure X)
  have eq (f : X → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂ρ) = ∫ x, f x ∂(μ : Measure X) :=
    (he (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)).symm
  have hp : IsProbabilityMeasure ρ := by
    constructor
    have mass := eq (fun _ => 1) continuous_const
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
      measure_univ, ENNReal.toReal_one] at mass
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ), mass, ENNReal.ofReal_one]
  exact ⟨⟨ρ,hp⟩,eq,Measure.measure_compl_support_of_regular (μ := ρ)⟩

end
end Erdos366.Prices.Laws
