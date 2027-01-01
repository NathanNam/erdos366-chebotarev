import A13Motion
import A13Model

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

/-- All tests over one embedded field. The measurable structure is the
Borel structure of the whole compact product, specified here explicitly. -/
def AllTests (H : ColdPrice A) (i : K →+* A) : Prop :=
  let : MeasurableSpace (Family H i 1) := borel _
  ∃ μ : ProbabilityMeasure (Family H i 1), ∀ (T : Test K) (t : ℝ) (ht : 0 < t),
    Summable (expense μ T ht) ∧
    (∑' w, expense μ T ht w) ≤ t * Price.arch T.entries

theorem all_tests [CharZero A] [Algebra.IsAlgebraic ℚ A] (hf : H.ProductFormulaAt i) :
    AllTests H i := by
  let : MeasurableSpace (Family H i 1) := borel _
  let : BorelSpace (Family H i 1) := ⟨rfl⟩
  exact all_scales hf

/-- H is common. The probability measure can still depend on K and i. -/
theorem one_field (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A),
      AllTests H i := by
  obtain ⟨H,hH⟩ := ColdPrice.exists_pf A
  exact ⟨H,fun {_} _ _ i => all_tests (hH i)⟩

/-- The one-field expectation bound with the samples and H already
defined on the algebraic closure. No compatibility of laws across fields. -/
theorem over_closure :
    ∃ H : ColdPrice (AlgebraicClosure ℚ),
      ∀ {K : Type} [Field K] [NumberField K] (i : K →+* AlgebraicClosure ℚ),
        AllTests H i :=
  one_field _

end
end Erdos366.Prices.Laws
