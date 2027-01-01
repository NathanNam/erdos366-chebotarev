import A13End
import A13Fiber
import P13Tower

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

/-- A sample over a rational prime acts on every entry of the ambient extension. -/
abbrev Pair (H : ColdPrice A) (v : FinPlace ℚ) := H.Sample (Rat.castHom A) 1 v

instance pairMeasurable : MeasurableSpace (Pair H v) := borel _
instance pairBorel : BorelSpace (Pair H v) := ⟨rfl⟩

abbrev PrimeLaws (H : ColdPrice A) := ∀ v : FinPlace ℚ, ProbabilityMeasure (Pair H v)

def event (H : ColdPrice A) (i : K →+* A) (v : FinPlace ℚ)
    (w : PPlace K v.resPrime.val) : Set (Pair H v) :=
  fiber H (Rat.castHom A) v i w

def readPlace (H : ColdPrice A) (i : K →+* A) (v : FinPlace ℚ)
    (w : PPlace K v.resPrime.val) : Pair H v → ℝ :=
  (event H i v w).indicator (fun _ => 1)

theorem readPlace_cont (i : K →+* A) (w : PPlace K v.resPrime.val) :
    Continuous (readPlace H i v w) :=
  continuous_indicator i w

end
end Erdos366.Prices.Laws
