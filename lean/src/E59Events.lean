import L211Newton

namespace Erdos366.Empirical

open OAI.NumberTheory.Transcendence.Arith
open Erdos366.Prices.Laws (PairLaws LocalPair induced Marginals place_cont scale_cont)
open MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
local notation "Qbar" => AlgebraicClosure ℚ

variable {K : Type} [Field K] [NumberField K]

/-- Select places of K above a single rational prime by restriction of the
unpowered absolute value. -/
def event (i : K →+* Qbar) (t : ℝ) (u : FinPlace ℚ)
    (V : Finset (PPlace K u.resPrime.val)) : Set (LocalPair Qbar u t) :=
  ⋃ z ∈ V, {q | ∀ x, q.place (i x) = z.val.abv x}

/-- The event has mass equal to the sum of the place weights. Its integral
is the same weighted sum of conditional averages, at any positive scale. -/
theorem selected {ρ : PairLaws Qbar} {t : ℝ} (hm : Marginals ρ) (ht : 0 < t)
    (i : K →+* Qbar) (u : FinPlace ℚ) (V : Finset (PPlace K u.resPrime.val))
    (f : LocalPair Qbar u t → ℝ) (hf : Integrable f (induced ρ ht u : Measure _)) :
    let μ := (induced ρ ht u : Measure (LocalPair Qbar u t))
    μ.real (event i t u V) = ∑ z ∈ V, z.val.place.weight ∧
      (∫ q in event i t u V, f q ∂μ) = ∑ z ∈ V, z.val.place.weight *
        ((∫ q in event i t u {z}, f q ∂μ) / z.val.place.weight) := by
  intro μ
  let A (z : PPlace K u.resPrime.val) : Set (LocalPair Qbar u t) :=
    {q | ∀ x, q.place (i x) = z.val.abv x}
  have hA (z) : MeasurableSet (A z) := by
    apply IsClosed.measurableSet
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (place_cont (i x)) continuous_const
  have hd : Set.PairwiseDisjoint (↑V) A := by
    intro z _ y _ hzy
    apply Set.disjoint_left.mpr
    intro q hz hy
    exact hzy (PPlace.abv_injective (AbsoluteValue.ext fun x => (hz x).symm.trans (hy x)))
  have hmass (z) : μ.real (A z) = z.val.place.weight := by
    rw [← hm i u z, measureReal_def, measureReal_def]
    unfold μ induced
    rw [ProbabilityMeasure.map_apply' _ (scale_cont ht).measurable.aemeasurable (hA z)]
    rfl
  constructor
  · exact (measureReal_biUnion_finset (μ := μ) hd (fun z _ => hA z)).trans
      (Finset.sum_congr rfl fun z _ => hmass z)
  · refine (integral_biUnion_finset V (s := A) (fun z _ => hA z) hd
      (fun _ _ => hf.integrableOn)).trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_div_cancel₀ _ z.val.place.weight_pos.ne']
    have he : event i t u {z} = A z := by simp [event, A]
    rw [he]

end
end Erdos366.Empirical
