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

/-- All tests, all scales and all finite prime sums over this embedding. -/
def Fits (ν : PrimeLaws H) (i : K →+* A) : Prop :=
  (∀ (v : FinPlace ℚ) (w : PPlace K v.resPrime.val),
    placeMass ν i v w = w.val.place.weight) ∧
  ∀ (T : Test K) (t : ℝ) (ht : 0 < t) (s : Finset (FinPlace ℚ)),
    ∑ v ∈ s, primeCost ν i T ht v ≤ t * Price.arch T.entries

variable [Algebra.IsAlgebraic ℚ A]

theorem continuous_expect (f : Pair H v → ℝ) (hf : Continuous f) :
    Continuous (fun ν : PrimeLaws H => ∫ q, f q ∂(ν v : Measure (Pair H v))) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨f,hf⟩ : ContinuousMap (Pair H v) ℝ)).comp (continuous_apply v)

theorem fits_closed (i : K →+* A) :
    IsClosed {ν : PrimeLaws H | Fits ν i} := by
  unfold Fits
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (continuous_expect _ (readPlace_cont i w)) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun T => isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_iInter fun s => isClosed_le (continuous_finsetSum s
        (fun v _ => continuous_expect _ (damage_cont (v := v) i T ht))) continuous_const

end
end Erdos366.Prices.Laws
