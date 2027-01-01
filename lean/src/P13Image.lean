import P13Induced
import P13Cost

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

def restricted (i : K →+* A) (v : FinPlace ℚ) (w : PPlace K v.resPrime.val) :
    Set (LocalPair A v 1) :=
  {q | ∀ y, q.place (i y) = w.val.abv y}

theorem restricted_closed (i : K →+* A) (w : PPlace K v.resPrime.val) :
    IsClosed (restricted i v w) := by
  simp only [restricted,Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_eq (place_cont (i y)) continuous_const

theorem lift_mass (ν : PrimeLaws H) (i : K →+* A) (v : FinPlace ℚ)
    (w : PPlace K v.resPrime.val) :
    (liftLaws ν v : Measure (LocalPair A v 1)).real (restricted i v w) =
      (ν v : Measure (Pair H v)).real (event H i v w) := by
  rw [measureReal_def,liftLaws,ProbabilityMeasure.map_apply'
    _ include_cont.measurable.aemeasurable (restricted_closed i w).measurableSet]
  rfl

def Conull (μ : ProbabilityMeasure (LocalPair A v t)) : Prop :=
  (μ : Measure (LocalPair A v t)) ((μ : Measure (LocalPair A v t)).support)ᶜ = 0

def ImageLaws (ρ : PairLaws A) : Prop :=
  ∀ v, Conull (ρ v) ∧ ∀ (t : ℝ) (ht : 0 < t), Conull (induced ρ ht v) ∧
    (induced ρ ht v : Measure (LocalPair A v t)).support =
      changeScale ht '' (ρ v : Measure (LocalPair A v 1)).support

variable [Algebra.IsAlgebraic ℚ A]

theorem image_laws (ν : PrimeLaws H)
    (hc : ∀ v, (ν v : Measure (Pair H v)) ((ν v : Measure (Pair H v)).support)ᶜ = 0) :
    ImageLaws (liftLaws ν) := by
  intro v
  obtain ⟨he,hm⟩ := push_support (ν v) (hc v) includePair include_cont
  refine ⟨hm,fun t ht => ?_⟩
  rw [induced_eq]
  obtain ⟨h,h'⟩ := push_support (ν v) (hc v) (changeScale ht ∘ includePair)
    ((scale_cont ht).comp include_cont)
  exact ⟨h',by rw [h,liftLaws,he,Set.image_image]; rfl⟩

theorem lift_dominated (ν : PrimeLaws H)
    (hc : ∀ v, (ν v : Measure (Pair H v)) ((ν v : Measure (Pair H v)).support)ᶜ = 0)
    (v : FinPlace ℚ) (q : LocalPair A v 1)
    (hq : q ∈ (liftLaws ν v : Measure (LocalPair A v 1)).support)
    (ht : 0 < t) [Finite X] (L : Layout Plane X)
    {T : X → A} (hint : ∀ x, IsIntegral ℤ (T x)) :
    (changeScale ht q).price.val L T ≤ H.val L T := by
  have he := (push_support (ν v) (hc v) includePair include_cont).1
  rw [liftLaws,he] at hq
  obtain ⟨p,_,rfl⟩ := hq
  exact dominated p ht L hint

end
end Erdos366.Prices.Laws
