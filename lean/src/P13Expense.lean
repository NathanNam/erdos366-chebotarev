import P13Image
import P13Projection

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

def localValue (q : LocalPair A v t) : Functional circleWidth q.av :=
  fromLibrary q.price

/-- Values in the literal circle-width interface. The unbot defaults
are never used on a nonzero test, even when a local value is negative. -/
def gap (G : Functional circleWidth (trivAV A)) (T : Test A)
    (q : LocalPair A v t) : ℝ :=
  (G.val T.sites T.entries).unbotD 0 - ((localValue q).val T.sites T.entries).unbotD 0

def expected (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A)
    (T : Test A) (ht : 0 < t) (v : FinPlace ℚ) : ℝ :=
  ∫ q, gap G T q ∂(induced ρ ht v : Measure (LocalPair A v t))

theorem gap_cont (G : Functional circleWidth (trivAV A)) (T : Test A) :
    Continuous (fun q : LocalPair A v t => gap G T q) :=
  continuous_const.sub (price_cont T.sites T.entries)

omit [NumberField K] in
theorem expected_eq (ν : PrimeLaws H) (i : K →+* A) (T : Test K)
    (ht : 0 < t) (v : FinPlace ℚ) :
    expected (fromLibrary H.toPrice) (liftLaws ν) (liftTest i T) ht v =
      primeCost ν i T ht v := by
  rw [expected,induced_eq,ProbabilityMeasure.toMeasure_map,integral_map
    ((scale_cont ht).comp include_cont).measurable.aemeasurable
    (gap_cont _ _).aestronglyMeasurable]
  rfl

theorem gap_integrable [Algebra.IsAlgebraic ℚ A] (ν : PrimeLaws H)
    (G : Functional circleWidth (trivAV A)) (T : Test A) (ht : 0 < t) (v : FinPlace ℚ) :
    Integrable (gap G T) (induced (liftLaws ν) ht v : Measure (LocalPair A v t)) := by
  rw [induced_eq,ProbabilityMeasure.toMeasure_map]
  have hc := (scale_cont (A := A) (v := v) ht).comp (include_cont (H := H))
  exact (integrable_map_measure (gap_cont G T).aestronglyMeasurable
    hc.measurable.aemeasurable).mpr
      (((gap_cont G T).comp hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

end
end Erdos366.Prices.Laws
