import DilParts
import DilCharBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def clippedShift (p : ℝ → ℂ) (R v : ℝ) := if v < R then p v else 0

variable {p : ℝ → ℂ} {C R x : ℝ}

theorem prim_clipped (p : ℝ → ℂ) (hr : 0 ≤ R) (hx : 0 ≤ x) :
    prim (clippedShift p R) x = prim p (min x R) := by
  have he : clippedShift p R = (Set.Iio R).indicator p := by
    funext v
    simp only [clippedShift,Set.indicator_apply,Set.mem_Iio]
  rw [he,prim,prim,intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le (le_min hx hr),
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc,
    integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm,Set.Ico_inter_Iio]

/-- Truncating the shift keeps the original primitive bound, with no loss. -/
theorem good_clipped (hp : GoodShift p C) (hr : 0 ≤ R) :
    GoodShift (clippedShift p R) C := by
  refine ⟨hp.nonneg,?_,?_⟩
  · intro a b ha hb
    have he : clippedShift p R = (Set.Iio R).indicator p := by
      funext v
      simp only [clippedShift,Set.indicator_apply,Set.mem_Iio]
    rw [he]
    exact ⟨(hp.int a b ha hb).1.integrable.indicator measurableSet_Iio,
      (hp.int a b ha hb).2.integrable.indicator measurableSet_Iio⟩
  · intro x hx
    rw [prim_clipped p hr hx]
    exact (hp.bound _ (le_min hx hr)).trans (mul_le_mul_of_nonneg_left
      (min_le_min (min_le_left _ _) le_rfl) hp.nonneg)

theorem clipped_small (hb : ∀ v : ℝ, 0 < v → ‖p v‖ ≤ 1)
    (R v : ℝ) (hv : 0 < v) : ‖clippedShift p R v‖ ≤ 1 := by
  unfold clippedShift
  split
  · exact hb v hv
  · simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms clippedShift
#print axioms prim_clipped
#print axioms good_clipped
#print axioms clipped_small
