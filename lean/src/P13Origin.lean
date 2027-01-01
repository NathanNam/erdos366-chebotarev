import P13Common
import P13DescendTest
import P13Invariance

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

/-- The entries may be defined over any embedded number field. -/
structure Origin (T : Test A) extends Input A where
  coordinates : T.index → source
  lifts : embedding ∘ coordinates = T.entries

variable [Algebra.IsAlgebraic ℚ A]

def origin (T : Test A) : Origin T := Classical.choice (by
  obtain ⟨K,_,_,i,a,he,_,_⟩ := descend_test T
  exact ⟨⟨⟨K,inferInstance,inferInstance,i⟩,a,he⟩⟩)

def hInfinity (T : Test A) : ℝ := Price.arch (origin T).coordinates

theorem height_lift (i : K →+* A) (T : Test K) :
    hInfinity (liftTest i T) = Price.arch T.entries := by
  let a := origin (liftTest i T)
  exact arch_invariant a.embedding i a.coordinates T.entries a.lifts

theorem height_formula (i : K →+* A) (T : Test K) :
    hInfinity (liftTest i T) = (Module.finrank ℚ K : ℝ)⁻¹ *
      ∑ σ : K →+* ℂ, Real.log (Real.sqrt (∑ᶠ x, ‖σ (T.entries x)‖ ^ 2)) :=
  (height_lift i T).trans (arch_average T.entries)

theorem represent (T : Test A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (i : K →+* A) (U : Test K),
      liftTest i U = T := by
  rcases T with ⟨X,hX,L,U,hU,hu⟩
  obtain ⟨K,_,_,i,a,he,hn,hi⟩ := descend_test (A := A) ⟨X,hX,L,U,hU,hu⟩
  change X → K at a
  change ∀ x : X, IsIntegral ℤ (a x) at hi
  change i ∘ a = U at he
  subst U
  exact ⟨K,inferInstance,inferInstance,i,⟨X,hX,L,a,hn,hi⟩,rfl⟩

end
end Erdos366.Prices.Laws
