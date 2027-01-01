import SK171Mean
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.RealLocal Global366.Jet.L63
open Erdos366.Layer Erdos366.Transport Erdos366.Cells MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Shift the scalar contact integral from the fixed base to the
dilated mesh band before changing variables. -/
theorem contactIntegral (p : Nat.Primes) (f g : ℝ → ℝ) (r c : ℝ)
    (hr : 0 < r) (hc : 0 < c)
    (hb : (∫ u in Set.Ico 1 (p.val:ℝ), f u / u^2) =
      ∫ u in Set.Ico (c*r) ((p.val:ℝ)*(c*r)), f u / u^2)
    (he : ∀ u ∈ Set.Ico r ((p.val:ℝ)*r), f (c*u) = Real.log p.val * g u) :
    (∫ u in Set.Ico 1 (p.val:ℝ), f u / u^2) =
      Real.log p.val * (∫ u in Set.Ico r ((p.val:ℝ)*r), g u/u^2) / c := by
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
  have hr' : r ≤ (p.val:ℝ)*r := le_mul_of_one_le_left hr.le hp
  let F := fun u => f u / u^2
  have ht : (∫ u in Set.Ico (c*r) ((p.val:ℝ)*(c*r)), F u) =
      ∫ u in Set.Ico r ((p.val:ℝ)*r), c * F (c*u) := by
    rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (le_mul_of_one_le_left (mul_pos hc hr).le hp), ← intervalIntegral.integral_of_le hr',
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left F hc.ne',
      smul_eq_mul, mul_inv_cancel_left₀ hc.ne',mul_left_comm (p.val:ℝ) c r]
  rw [hb,ht,← integral_const_mul,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  have hu' := hr.trans_le hu.1
  dsimp only [F]
  rw [he u hu]
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contactIntegral
