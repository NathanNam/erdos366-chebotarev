import TailRegularBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- A change at 1 or on the nonpositive axis does not affect the transform. -/
theorem pole_congr {f g : ℝ → ℂ} (s : ℂ)
    (h : ∀ v : ℝ, 0 < v → v ≠ 1 → f v = g v) : mellin f s = mellin g s := by
  have hne : ∀ᵐ v : ℝ, v ≠ 1 := by
    rw [ae_iff]
    simp
  unfold mellin
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hne] with v hv hn
  simp only [h v hv hn]

/-- The upper tail of the linear term has Mellin transform 1/(s-1). -/
theorem pole_tail {s : ℂ} (hs : 1 < s.re) :
    HasMellin (Set.indicator (Ioi (1:ℝ)) (fun v : ℝ => (v:ℂ))) (-s) (1/(s-1)) := by
  have ha : (-s).re < -1 := by rw [neg_re]; linarith
  have hb : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hc : HasMellin (Set.indicator (Ioi (1:ℝ)) (fun _ : ℝ => (1:ℂ))) (-s+1) (1/(s-1)) := by
    simp_rw [HasMellin, mellin, MellinConvergent, ← indicator_smul, IntegrableOn,
      integrable_indicator_iff measurableSet_Ioi, smul_eq_mul, integral_indicator measurableSet_Ioi,
      mul_one, IntegrableOn, Measure.restrict_restrict_of_subset hb, add_sub_cancel_right]
    refine ⟨integrableOn_Ioi_cpow_of_lt ha zero_lt_one, ?_⟩
    rw [integral_Ioi_cpow_of_lt ha zero_lt_one, ofReal_one, one_cpow,
      show -s + 1 = -(s-1) by ring, neg_div_neg_eq]
  simp_rw [HasMellin, ← MellinConvergent.cpow_smul, ← mellin_cpow_smul, ← indicator_smul,
    smul_eq_mul, mul_one, cpow_one] at hc
  exact hc

/-- Recover the uncorrected transform in its original half-plane. -/
theorem pole_high {f : ℝ → ℂ} {A s : ℂ} (hs : 1 < s.re)
    (hz : ∀ v : ℝ, 0 < v → v < 1 → f v = 0)
    (hu : MellinConvergent (clipped (fun v : ℝ => f v - A * (v:ℂ))) (-s)) :
    mellin f (-s) = mellin (clipped (fun v : ℝ => f v - A * (v:ℂ))) (-s) + A/(s-1) := by
  have hc := hasMellin_const_smul (pole_tail hs).1 A
  have he := (hasMellin_add hu hc.1).2
  rw [hc.2,(pole_tail hs).2,smul_eq_mul,← mul_div_assoc,mul_one] at he
  refine (pole_congr _ ?_).trans he
  intro v hv hn
  rcases lt_or_gt_of_ne hn with h|h
  · simp [clipped,h.not_ge,hz v hv h,indicator_of_notMem (show v ∉ Ioi 1 from h.not_gt)]
  · simp [clipped,h.le,indicator_of_mem (show v ∈ Ioi 1 from h)]

/-- On the other side of the pole it is the lower interval that contributes.
The sign from subtracting the linear term cancels the sign in 1/(1-s). -/
theorem pole_low {f : ℝ → ℂ} {A s : ℂ} (hs : s.re < 1)
    (hz : ∀ v : ℝ, 0 < v → v < 1 → f v = 0)
    (hu : MellinConvergent (clipped (fun v : ℝ => f v - A * (v:ℂ))) (-s)) :
    mellin (fun v : ℝ => f v - A * (v:ℂ)) (-s) =
      mellin (clipped (fun v : ℝ => f v - A * (v:ℂ))) (-s) + A/(s-1) := by
  have hh := hasMellin_cpow_Ioc 1 (s := -s) (by rw [neg_re,one_re]; linarith)
  simp only [cpow_one] at hh
  have hc := hasMellin_const_smul hh.1 (-A)
  have he := (hasMellin_add hu hc.1).2
  rw [hc.2,hh.2,smul_eq_mul,← mul_div_assoc,mul_one,
    show -s + 1 = -(s-1) by ring,neg_div_neg_eq] at he
  refine (pole_congr _ ?_).trans he
  intro v hv hn
  rcases lt_or_gt_of_ne hn with h|h
  · simp [clipped,h.not_ge,hz v hv h,indicator_of_mem (show v ∈ Ioc 0 1 from ⟨hv,h.le⟩)]
  · simp [clipped,h.le,indicator_of_notMem (show v ∉ Ioc 0 1 from fun hx => h.not_ge hx.2)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pole_congr
#print axioms pole_tail
#print axioms pole_high
#print axioms pole_low
