import P13Origin
import P13Expense
import P13Universal
import P13Prime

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

def Geometric (G : Functional circleWidth (trivAV A)) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) {t : ℝ}, 0 < t →
    G.val (L.map (t • ·)) T = scaleBot t (G.val L T)

def Marginals (ρ : PairLaws A) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A)
    (v : FinPlace ℚ) (w : PPlace K v.resPrime.val),
    (ρ v : Measure (LocalPair A v 1)).real (restricted i v w) = w.val.place.weight

/-- Every pair in the same support, even for zero integral tensors. -/
def Dominates (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A) : Prop :=
  ∀ (v : FinPlace ℚ) (q : LocalPair A v 1), q ∈ (ρ v : Measure (LocalPair A v 1)).support →
    ∀ (t : ℝ) (ht : 0 < t) {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
      (∀ x, IsIntegral ℤ (T x)) → (localValue (changeScale ht q)).val L T ≤ G.val L T

def ScaleRule (A : Type) [Field A] [CharZero A] : Prop :=
  ∀ (v : FinPlace ℚ) (q : LocalPair A v 1) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → A),
    (∀ (t : ℝ) (ht : 0 < t),
      (localValue (changeScale ht q)).val L T =
        scaleBot t ((localValue q).val (L.map (t⁻¹ • ·)) T)) ∧
    Continuous (fun r : Set.Ioi (0 : ℝ) =>
      ((localValue (changeScale (Set.mem_Ioi.mp r.property) q)).val L T).unbotD 0)

theorem scale_rule (A : Type) [Field A] [CharZero A] : ScaleRule A :=
  fun _ q {_} _ L T => ⟨fun _ ht => changeScale_val q ht L T,scale_motion q L T⟩

variable [Algebra.IsAlgebraic ℚ A]

/-- Expectation under the actual induced probability measure at scale t. -/
def Budget (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A) : Prop :=
  ∀ (T : Test A) (t : ℝ) (ht : 0 < t),
    (∀ v, Integrable (gap G T) (induced ρ ht v : Measure (LocalPair A v t))) ∧
    Summable (expected G ρ T ht) ∧
    (∑' v, expected G ρ T ht v) ≤ t * hInfinity T

theorem comparison (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule A ∧ Dominates G ρ ∧ Budget G ρ := by
  obtain ⟨H,ν,hc,hν⟩ := universal A
  refine ⟨fromLibrary H.toPrice,liftLaws ν,fun {_} _ L T {_} ht => H.hom L T ht,?_,
    image_laws ν hc,scale_rule A,?_,?_⟩
  · intro K _ _ i v w
    exact (lift_mass ν i v w).trans ((hν i).1 v w)
  · intro v q hq t ht X _ L T hint
    exact lift_dominated ν hc v q hq ht L hint
  · intro T t ht
    refine ⟨gap_integrable ν _ T ht,?_⟩
    obtain ⟨K,_,_,i,U,rfl⟩ := represent T
    rw [funext (expected_eq ν i U ht),height_lift]
    exact (hν i).2 U t ht

end
end Erdos366.Prices.Laws
