import AZ78Curve


namespace Erdos366.GuardShift
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval

/-- An explicit distant secant. x and y may be in either order. -/
theorem distant (x y M L ε : ℝ) (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ t w : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ (1-t)*x+t*w = y ∧
      t*(M + L*|w|) ≤ L*|y-x| + ε := by
  let B := |M| + L*|x| + ε
  have hB : 0 < B := by unfold B; positivity
  let t := ε / B
  have ht : 0 < t := div_pos he hB
  have tb : t*B = ε := div_mul_cancel₀ _ hB.ne'
  have hu : t ≤ 1 := (div_le_one hB).mpr (le_add_of_nonneg_left (by positivity))
  let w := x + (y-x)/t
  have hw : t*w = t*x + (y-x) := by
    unfold w
    rw [mul_add,mul_div_cancel₀ _ ht.ne']
  have a : t*|w| ≤ t*|x| + |y-x| := by
    simpa only [abs_mul,abs_of_pos ht] using
      (calc |t*w| = |t*x + (y-x)| := congrArg abs hw
            _ ≤ |t*x| + |y-x| := abs_add_le ..)
  have b : t*(M + L*|x|) ≤ ε := by
    apply le_trans _ tb.le
    exact mul_le_mul_of_nonneg_left (add_le_add_left (le_abs_self M) _ |>.trans
      (le_add_of_nonneg_right he.le)) ht.le
  refine ⟨t,w,⟨ht.le,hu⟩,by linarith only [hw],?_⟩
  linarith only [b,mul_le_mul_of_nonneg_left a hL]

end
end Erdos366.GuardShift
