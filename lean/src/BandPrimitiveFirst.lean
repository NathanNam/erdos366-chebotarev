import PulseSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Reflection
variable {M : ℕ}

def saw (x : ℝ) := Int.fract x - 1/2

theorem saw_period : Function.Periodic saw 1 := by
  intro x
  simp only [saw, Int.fract_add_one]

theorem saw_interval (a b : ℝ) : IntervalIntegrable saw volume a b := by
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  apply hi.mono_fun (measurable_fract.sub measurable_const).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_one, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

theorem saw_short {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    (∫ t in (0:ℝ)..x, saw t) = (x^2-x)/2 := by
  have he : (∫ t in (0:ℝ)..x, saw t) = ∫ t in (0:ℝ)..x, t - 1/2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro t ht
    exact congrArg (fun y : ℝ => y - 1/2)
      (Int.fract_eq_self.mpr ⟨ht.1.le, ht.2.trans_le h₁⟩)
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 x :=
    continuous_id.intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub hi intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem saw_exact (x : ℝ) :
    (∫ t in (0:ℝ)..x, saw t) = ((Int.fract x)^2 - Int.fract x) / 2 := by
  let u := Int.fract x
  have he : (∫ t in u..u + ⌊x⌋ • (1:ℝ), saw t) = 0 := by
    rw [saw_period.intervalIntegral_add_zsmul_eq ⌊x⌋ u saw_interval,
      saw_period.intervalIntegral_add_eq u 0,zero_add,saw_short zero_le_one le_rfl]
    simp
  rw [show u + ⌊x⌋ • (1:ℝ) = x by
    rw [zsmul_eq_mul, mul_one]
    exact Int.fract_add_floor _] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (saw_interval 0 u) (saw_interval u x),
    he,add_zero,saw_short (Int.fract_nonneg _) (Int.fract_lt_one _).le]

theorem saw_bound (a b : ℝ) : |∫ t in a..b, saw t| ≤ 1/8 := by
  have hr (x : ℝ) : -(1/8) ≤ (∫ t in (0:ℝ)..x, saw t) ∧
      (∫ t in (0:ℝ)..x, saw t) ≤ 0 := by
    rw [saw_exact]
    constructor
    · nlinarith [sq_nonneg (Int.fract x - 1/2)]
    · nlinarith [Int.fract_nonneg x,Int.fract_lt_one x]
  have hs := intervalIntegral.integral_add_adjacent_intervals (saw_interval 0 a) (saw_interval a b)
  exact abs_le.mpr ⟨by linarith [hr a,hr b], by linarith [hr a,hr b]⟩

theorem saw_linear_interval {u : ℝ} (hu : 0 < u) (v a b : ℝ) :
    IntervalIntegrable (fun t => saw (u*t+v)) volume a b := by
  have h : IntervalIntegrable (fun t => saw (t+v)) volume (u*a) (u*b) :=
    (IntervalIntegrable.comp_add_right_iff (f:=saw) (c:=v)).mpr (saw_interval _ _)
  simpa only [mul_div_cancel_left₀ _ hu.ne'] using h.comp_mul_left (c:=u)

theorem saw_linear_bound {u : ℝ} (hu : 0 < u) (v a b : ℝ) :
    |∫ t in a..b, saw (u*t+v)| ≤ u⁻¹/8 := by
  rw [intervalIntegral.integral_comp_mul_add saw hu.ne', smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hu)]
  convert mul_le_mul_of_nonneg_left (saw_bound (u*a+v) (u*b+v)) (inv_pos.mpr hu).le using 1
  ring

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection

#print axioms saw_exact
#print axioms saw_linear_interval
#print axioms saw_linear_bound
