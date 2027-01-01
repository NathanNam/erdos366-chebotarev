import P13Pair
import P13Cost
import P13Average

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

variable [MeasurableSpace (Family H j 1)]

/-- The same averaged law must evaluate every continuous observable. -/
def Projects (μ : ProbabilityMeasure (Family H j 1)) (ν : PrimeLaws H) : Prop :=
  ∀ (v : FinPlace ℚ) (f : Pair H v → ℝ), Continuous f →
    (∫ q, f q ∂(ν v : Measure (Pair H v))) =
      ∑ u : PPlace F v.resPrime.val, u.val.place.weight *
        ∫ P, f (forgetToPrime v u P) ∂(μ : Measure (Family H j 1))

theorem projects_exists [Algebra.IsAlgebraic ℚ A] [BorelSpace (Family H j 1)]
    (μ : ProbabilityMeasure (Family H j 1)) : ∃ ν : PrimeLaws H, Projects μ ν := by
  have h (v : FinPlace ℚ) := average_law μ (fun u => forgetToPrime v u)
    (fun u => continuous_forgetToPrime u) (fun u => u.val.place.weight)
    (fun u => u.val.place.weight_pos.le) (pweight_one F v.resPrime.property)
  choose ν hν using h
  exact ⟨ν,hν⟩

variable {μ : ProbabilityMeasure (Family H j 1)} {ν : PrimeLaws H}

/-- Exact place distribution even in a proper subfield. -/
theorem projected_mass (hp : Projects μ ν) (e : K →+* F) (v : FinPlace ℚ)
    (w : PPlace K v.resPrime.val) :
    placeMass ν (j.comp e) v w = w.val.place.weight := by
  unfold placeMass
  rw [hp v _ (readPlace_cont _ w), ← pweight_comap e w]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [place_test,integral_const,probReal_univ,one_smul]
  split <;> simp

def liftTest (e : K →+* F) (T : Test K) : Test F where
  index := T.index
  fin := T.fin
  sites := T.sites
  entries := e ∘ T.entries
  nz := T.map_ne e
  integral x := (T.integral x).map e.toIntAlgHom

theorem lift_arch (e : K →+* F) (T : Test K) :
    Price.arch (liftTest e T).entries = Price.arch T.entries :=
  Price.arch_map e T.entries

omit [NumberField K] in
/-- The factor at each place occurs once, already in the pushed law. -/
theorem projected_cost (hp : Projects μ ν) (e : K →+* F)
    (T : Test K) (ht : 0 < t) (v : FinPlace ℚ) :
    primeCost ν (j.comp e) T ht v =
      ∑ u : PPlace F v.resPrime.val, expense μ (liftTest e T) ht u.val := by
  unfold primeCost
  rw [hp v _ (damage_cont _ T ht)]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold expense part
  rw [integral_const_mul]
  rfl

end
end Erdos366.Prices.Laws
