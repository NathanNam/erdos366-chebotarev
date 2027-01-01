import PulsePNTExpression
import PulsePNTNewman
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT


/-- The common mean term converges exactly when the weighted discrepancy does. -/
theorem constantPart_iff {L : ℝ} :
    Tendsto constantPart atTop (𝓝 L) ↔
      Tendsto J atTop (𝓝 (-4*(L + J (1/2)/4))) := by
  rw [← dyadic_iff]
  constructor
  · intro h
    apply (h.add_const (J (1/2) / 4)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [constantPart_eq x hx, sub_add_cancel]
  · intro h
    have hl := h.sub_const (J (1/2) / 4)
    rw [add_sub_cancel_right] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (constantPart_eq x hx).symm

theorem pnt_of_mean {L : ℝ} (h : Tendsto constantPart atTop (𝓝 L)) : PNT :=
  newman (constantPart_iff.mp h)

/-- It suffices to have convergence, with any limit, for the pairing and
the residual terms after removing the common mean contribution. -/
theorem pnt_of_decomposition {E F : ℝ → ℝ} {a b : ℝ}
    (heq : ∀ᶠ x in atTop, 2 * E x = F x + constantPart x)
    (he : Tendsto E atTop (𝓝 a)) (hf : Tendsto F atTop (𝓝 b)) : PNT := by
  apply pnt_of_mean (L := 2*a-b)
  apply ((he.const_mul 2).sub hf).congr'
  filter_upwards [heq] with x hx
  rw [hx,add_sub_cancel_left]


end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms constantPart_iff
#print axioms pnt_of_mean
#print axioms pnt_of_decomposition
