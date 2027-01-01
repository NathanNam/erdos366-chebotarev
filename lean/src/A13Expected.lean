import A13Simultaneous

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

open MeasureTheory
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

/-- Nonnegative expectations with a common bound on all partial sums. -/
theorem sum_bound {J : Type*} {f : J → ℝ} {C : ℝ} (hn : ∀ j, 0 ≤ f j)
    (hb : ∀ s : Finset J, ∑ j ∈ s, f j ≤ C) :
    Summable f ∧ (∑' j, f j) ≤ C := by
  have hs := summable_of_sum_le hn hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

variable [MeasurableSpace (Family H i t)] [BorelSpace (Family H i t)]

def meanPart (μ : ProbabilityMeasure (Family H i t)) (T : Test K) (w : FinPlace K) : ℝ :=
  ∫ P, part P T w ∂(μ : Measure (Family H i t))

theorem mean_bound (μ : ProbabilityMeasure (Family H i t))
    (hm : ∀ d : Demand K, (∫ P, bill P d ∂(μ : Measure (Family H i t))) ≤ 0)
    (T : Test K) :
    Summable (meanPart μ T) ∧ (∑' w, meanPart μ T w) ≤ t * Price.arch T.entries := by
  have hi (w : FinPlace K) : Integrable (fun P => part P T w) (μ : Measure (Family H i t)) :=
    (continuous_part T w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine sum_bound (fun w => integral_nonneg (fun P => part_nn P T w)) ?_
  intro s
  have hb := hm (s,T)
  simp only [bill] at hb
  rw [integral_sub (integrable_finsetSum _ (fun w _ => hi w)) (integrable_const _),
    integral_finsetSum s (fun w _ => hi w),integral_const,probReal_univ,one_smul] at hb
  exact sub_nonpos.mp hb

theorem field_law (hf : H.ProductFormulaAt i) (ht : 0 < t) :
    ∃ μ : ProbabilityMeasure (Family H i t), ∀ T : Test K,
      Summable (meanPart μ T) ∧ (∑' w, meanPart μ T w) ≤ t * Price.arch T.entries := by
  obtain ⟨μ,hm⟩ := simultaneous_law hf ht
  exact ⟨μ,mean_bound μ hm⟩

end
end Erdos366.Prices.Laws
