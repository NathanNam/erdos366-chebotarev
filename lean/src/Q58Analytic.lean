import Q58Node
import Q58Rotate
import Mathlib.Analysis.Analytic.Constructions
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
variable {Xf Lf : E → Matrix n n ℂ} {Wf Zf : E → n → ℂ}

theorem bilinear_at {D F H : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ D] [FiniteDimensional ℂ F] (m : D →ₗ[ℂ] F →ₗ[ℂ] H)
    {p : E → D} {q : E → F} (hp : AnalyticAt ℂ p z) (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun t => m (p t) (q t)) z := by
  let b : D →L[ℂ] F →L[ℂ] H := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp m)
  exact (b.analyticAt_bilinear _).comp (hp.prod hq)

omit [DecidableEq n] in
theorem dot_at (hw : AnalyticAt ℂ Wf z) (hu : AnalyticAt ℂ Zf z) :
    AnalyticAt ℂ (fun t => Wf t ⬝ᵥ Zf t) z :=
  bilinear_at (dotProductBilin ℂ ℂ) hw hu

theorem action_at (hx : AnalyticAt ℂ Xf z) (hw : AnalyticAt ℂ Wf z) :
    AnalyticAt ℂ (fun t => Xf t *ᵥ Wf t) z :=
  bilinear_at (mulVecBilin ℂ ℂ) hx hw

theorem transpose_at (hx : AnalyticAt ℂ Xf z) :
    AnalyticAt ℂ (fun t => (Xf t)ᵀ) z := by
  let u := LinearMap.toContinuousLinearMap (transposeLinearEquiv n n ℂ ℂ).toLinearMap
  exact (u.analyticAt _).comp hx

theorem inverse_at (hx : AnalyticAt ℂ Xf z) (hu : IsUnit (Xf z)) :
    AnalyticAt ℂ (fun t => (Xf t)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  have h : AnalyticAt ℂ Ring.inverse (Xf z) := analyticAt_inverse hu.unit
  exact h.comp hx

/-- The conjugated arguments in this formula are constants with respect
to the parameters. In particular we never conjugate Wf or Xf. -/
theorem node_at (hx : AnalyticAt ℂ Xf z) (hw : AnalyticAt ℂ Wf z)
    (hj : IsUnit (denom (Xf z) C)) (T : Matrix n n ℂ) (h : n → ℂ) :
    AnalyticAt ℂ (fun t => squeeze T (Xf t) C) z ∧
    AnalyticAt ℂ (fun t => moved T (Xf t) C (shift (Xf t) (Wf t) h)) z ∧
    AnalyticAt ℂ (fun t => increment C (Xf t) (Wf t) h) z := by
  have hi : AnalyticAt ℂ (fun t => (denom (Xf t) C)⁻¹) z :=
    inverse_at (analyticAt_const.add (hx.mul analyticAt_const)) hj
  have hs : AnalyticAt ℂ (fun t => shift (Xf t) (Wf t) h) z :=
    (hw.add analyticAt_const).add (action_at hx analyticAt_const)
  refine ⟨((analyticAt_const.mul hi).mul (hx.add analyticAt_const)).mul analyticAt_const,
    action_at (analyticAt_const.mul hi) hs, ?_⟩
  exact (dot_at analyticAt_const (((hw.add hw).add analyticAt_const).add
    (action_at hx analyticAt_const))).sub
    (dot_at hs (action_at (analyticAt_const.mul hi) hs))

end
end Erdos366.Change
