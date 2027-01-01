import BN78Limits

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

/-- The source's K_* ≤ b G^C regime, uniformly over B in the indicated
range. C need not be an integer. -/
theorem eventual_budget (D : ℕ) (C : ℝ) :
    ∀ᶠ G : ℝ in atTop, ∀ B : ℝ, 1 ≤ B →
      B ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * G^C →
      allowance D (offset G) ≤ reserve D B / 2 := by
  let L : ℝ := 4 * 2^D * 4^D * D
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max L (max 3 C)))] with G hg big
  intro B hb hi
  let x := Real.log G
  have hl : L ≤ x := (le_max_left _ _).trans big
  have hx : 3 ≤ x := le_trans (le_max_left _ C) ((le_max_right _ _).trans big)
  have hC : C ≤ x := le_trans (le_max_right _ _) ((le_max_right _ _).trans big)
  have x0 : 0 ≤ x := by linarith
  have hB : 0 < B := by linarith
  have m : (⌈Real.exp (x^2)⌉₊:ℝ) ≤ Real.exp (x^2+1) := by
    have f := Nat.ceil_lt_add_one (Real.exp_pos (x^2)).le
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 1,Real.add_one_le_exp (x^2),sq_nonneg x]
  have upper : B ≤ Real.exp (x^3) := by
    rw [Real.rpow_def_of_pos hg] at hi
    refine hi.trans ((mul_le_mul_of_nonneg_right m (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    change x^2+1+x*C ≤ x^3
    nlinarith [mul_le_mul_of_nonneg_left hC x0,
      mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
  have bigL : L ≤ Real.exp (x^4-x^3) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have cube : 0 ≤ x^3 := by positivity
    have one : 1 ≤ x^3 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) cube,
      mul_le_mul_of_nonneg_left one x0]
  have p : L * (B * offset G) ≤ 1 := by
    calc
      _ ≤ Real.exp (x^4-x^3) * (Real.exp (x^3) * offset G) :=
        mul_le_mul bigL (mul_le_mul_of_nonneg_right upper (Real.exp_pos _).le)
          (mul_nonneg hB.le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = 1 := by
        change _ * (_ * Real.exp (-(x^4))) = 1
        rw [← Real.exp_add,← Real.exp_add,show x^4-x^3+(x^3+ -(x^4)) = 0 by ring,Real.exp_zero]
  unfold allowance reserve
  unfold L at p
  field_simp
  linarith only [p]

end
end Erdos366.AgreeGate
