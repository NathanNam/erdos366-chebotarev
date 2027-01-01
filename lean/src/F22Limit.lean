import A13Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace Erdos366.Prices.Laws
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- A common bound on finite sums of the increasing approximants passes
to the full sum. In particular the pointwise supremum is finite almost
everywhere at each individual index, even with different sample spaces. -/
theorem limit_budget {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (f : ∀ i, ℕ → X i → ℝ≥0∞)
    (hm : ∀ i n, Measurable (f i n)) (hu : ∀ i, Monotone (f i))
    {B : ℝ≥0∞} (hb : B < ⊤)
    (h : ∀ n, ∀ s : Finset I, (∑ i ∈ s, ∫⁻ x, f i n x ∂(μ i)) ≤ B) :
    (∑' i, ∫⁻ x, ⨆ n, f i n x ∂(μ i)) ≤ B ∧
      ∀ i, ∀ᵐ x ∂(μ i), (⨆ n, f i n x) < ⊤ := by
  have ht (i : I) : Tendsto (fun n => ∫⁻ x, f i n x ∂(μ i)) atTop
      (𝓝 (∫⁻ x, ⨆ n, f i n x ∂(μ i))) := by
    rw [lintegral_iSup (hm i) (hu i)]
    exact tendsto_atTop_iSup (fun m n hmn => lintegral_mono (hu i hmn))
  have hs (s : Finset I) : (∑ i ∈ s, ∫⁻ x, ⨆ n, f i n x ∂(μ i)) ≤ B := by
    apply le_of_tendsto (tendsto_finsetSum s (fun i _ => ht i))
    exact Eventually.of_forall (fun n => h n s)
  constructor
  · rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le hs
  · intro i
    apply ae_lt_top (Measurable.iSup (hm i))
    have hi : (∫⁻ x, ⨆ n, f i n x ∂(μ i)) ≤ B := by simpa using hs {i}
    exact (hi.trans_lt hb).ne

end
end Erdos366.Prices.Laws
