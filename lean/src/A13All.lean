import A13Expected
import A13Scale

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

def placed (T : Test K) (t : ℝ) : Test K := {T with sites := T.sites.map (t⁻¹ • ·)}

def scaled (P : Family H i 1) (ht : 0 < t) : Family H i t :=
  fun w => rescale (P w) ht

theorem continuous_scaled (ht : 0 < t) :
    Continuous (fun P : Family H i 1 => scaled P ht) := by
  refine continuous_pi fun w => continuous_iff_continuousAt.mpr fun P => ?_
  apply sample_tendsto
  · intro x
    simp only [scaled,rescale_av]
    exact (((continuous_sample_av x).comp (continuous_apply w)).rpow_const
      (fun _ => Or.inr ht.le)).continuousAt
  · intro X _ L T
    simp only [scaled,rescale_real]
    exact (continuous_const.mul
      ((continuous_sample_real (L.map (t⁻¹ • ·)) T).comp (continuous_apply w))).continuousAt

theorem part_scale (P : Family H i 1) (T : Test K) (ht : 0 < t) (w : FinPlace K) :
    part (scaled P ht) T w = t * part P (placed T t) w := by
  unfold part loss scaled
  rw [rescale_real, cold_real_div H T.sites _ ht]
  dsimp [placed]
  ring

variable [MeasurableSpace (Family H i 1)] [BorelSpace (Family H i 1)]

def expense (μ : ProbabilityMeasure (Family H i 1)) (T : Test K) (ht : 0 < t)
    (w : FinPlace K) : ℝ :=
  ∫ P, part (scaled P ht) T w ∂(μ : Measure (Family H i 1))

omit [BorelSpace (Family H i 1)] in
theorem expense_scale (μ : ProbabilityMeasure (Family H i 1)) (T : Test K)
    (ht : 0 < t) (w : FinPlace K) :
    expense μ T ht w = t * meanPart μ (placed T t) w := by
  simp only [expense,part_scale,integral_const_mul,meanPart]

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem integrable_scaled (μ : ProbabilityMeasure (Family H i 1)) (T : Test K)
    (ht : 0 < t) (w : FinPlace K) :
    Integrable (fun P => part (scaled P ht) T w) (μ : Measure (Family H i 1)) :=
  ((continuous_part T w).comp (continuous_scaled ht)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Take the random draw just once, before either the test or its scale. -/
theorem all_scales (hf : H.ProductFormulaAt i) :
    ∃ μ : ProbabilityMeasure (Family H i 1), ∀ (T : Test K) (t : ℝ) (ht : 0 < t),
      Summable (expense μ T ht) ∧
      (∑' w, expense μ T ht w) ≤ t * Price.arch T.entries := by
  obtain ⟨μ,hm⟩ := field_law hf zero_lt_one
  refine ⟨μ,fun T t ht => ?_⟩
  obtain ⟨hs,hb⟩ := hm (placed T t)
  rw [show expense μ T ht = fun w => t * meanPart μ (placed T t) w from
    funext (expense_scale μ T ht),tsum_mul_left]
  exact ⟨hs.mul_left t, mul_le_mul_of_nonneg_left (by simpa [placed] using hb) ht.le⟩

end
end Erdos366.Prices.Laws
