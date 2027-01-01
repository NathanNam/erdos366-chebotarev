import SK164End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Prime Finset MeasureTheory Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- A class-count statement at just one field, with Li based at 2. -/
def oldBareField (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ σ : Gal(K/ℚ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
    |(∑ n ∈ range (⌊t⌋₊+1), if oldClassPrime σ n then (1:ℝ) else 0) -
      ((oldClass σ).card : ℝ) / (Module.finrank ℚ K : ℝ) *
        (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤
      C * t * Real.exp (-(c * Real.sqrt (Real.log t)))

private def baseTwoLi (t : ℝ) : ℝ := ∫ u in (2:ℝ)..t, 1 / Real.log u

private theorem baseTwoLi_deriv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt baseTwoLi (1 / Real.log t) t := by
  have h0 (u : ℝ) (h : u ∈ Set.Icc 2 t) : 1 < u := one_lt_two.trans_le h.1
  have hc : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.Icc 2 t) :=
    continuousOn_const.div
      (continuousOn_id.log (fun u h => (zero_lt_one.trans (h0 u h)).ne'))
      (fun u h => (Real.log_pos (h0 u h)).ne')
  apply intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable_of_Icc ht)
  · exact (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos (one_lt_two.trans_le ht)).ne'

omit [IsGalois ℚ E] in
/-- A count with no exceptional term supplies the input with A=0.
The number 1/2 here is a dummy exponent. It asserts no zero. -/
theorem old_bare_iff : oldBareField E ↔ ExceptionalField E := by
  refine ⟨fun h => ?_,fun h => old_field_count h⟩
  refine ⟨baseTwoLi,?_,1/2,by norm_num,by norm_num,?_⟩
  · filter_upwards [eventually_ge_atTop 2] with t ht
    exact baseTwoLi_deriv ht
  intro σ
  obtain ⟨c,C,hc,hC,hs⟩ := h σ
  refine ⟨c,0,C,hc,le_rfl,hC,?_⟩
  filter_upwards [hs] with t ht
  rw [oldPrimeNumber_eq,zero_mul,zero_add]
  exact ht

theorem old_count_iff_exceptional : OldClassCount ↔ OldExceptional := by
  refine ⟨?_,old_count_of_exceptional⟩
  intro h K _ _ _ hi
  exact old_bare_iff.mp (h K hi)

/-- Recover the class-weighted prefix estimate from a single label.
In particular, all-subset and two-sided interval estimates are not
needed for the reverse implication. -/
theorem old_log_back (σ : Gal(E/ℚ)) (c C : ℝ)
    (h : ∀ t : ℝ, 2 ≤ t →
      |logSum {σ} t - (1 / (Module.finrank ℚ E : ℝ)) * t| ≤
        C * (t * Real.exp (-c * Real.sqrt (Real.log t)))) :
    ∀ t : ℝ, 2 ≤ t →
      |(∑ n ∈ range (⌊t⌋₊+1), (if oldClassPrime σ n then (1:ℝ) else 0) * Real.log n) -
        ((oldClass σ).card : ℝ) / Module.finrank ℚ E * t| ≤
          (((oldClass σ).card : ℝ) * C) * (t * Real.exp (-c * Real.sqrt (Real.log t))) := by
  intro t ht
  have hk := oldClass_pos σ
  have H := mul_le_mul_of_nonneg_left (h t ht) hk.le
  have hm : ((oldClass σ).card : ℝ) * (1 / (Module.finrank ℚ E : ℝ) * t) =
      ((oldClass σ).card : ℝ) / Module.finrank ℚ E * t := by ring
  rw [old_log_term,← abs_of_pos hk] at H
  rw [← abs_mul,mul_sub,abs_of_pos hk,mul_div_cancel₀ _ hk.ne',hm] at H
  simpa only [mul_assoc] using H

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldBareField
#print axioms Erdos366.Skeleton.Neutral.old_bare_iff
#print axioms Erdos366.Skeleton.Neutral.old_count_iff_exceptional
#print axioms Erdos366.Skeleton.Neutral.old_log_back
