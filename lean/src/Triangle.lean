import AN76Cut

namespace Erdos366.CarryCut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical
open MeasureTheory OAI.NumberTheory.Beal.Cone

/-- Quadratic upper support of the Euclidean norm along a horizontal line. -/
theorem tangent (a d : ℝ) :
    √(1+(a+d)^2) - √(1+a^2) - a/√(1+a^2)*d ≤ d^2/2 := by
  let u := √(1+a^2)
  let v := √(1+(a+d)^2)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by nlinarith)
  have hx : u^2 = 1 + a^2 := Real.sq_sqrt (by positivity)
  have hy : v^2 = 1 + (a+d)^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < u := zero_lt_one.trans_le hu
  change v - u - a/u*d ≤ _
  rw [div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ hp]
  nlinarith only [hx,hy,sq_nonneg (u-v),mul_le_mul_of_nonneg_right hu (sq_nonneg d)]

def err (B : Set ℝ) (a d s : ℝ) :=
  |a+d-s| - |a-s| - (B.indicator (fun _ => 2*d) s - d)

theorem err_integrable {B : Set ℝ} (h : MeasurableSet B) (a d : ℝ) :
    Integrable (err B a d) slopeVol :=
  ((integrable_slope_sub (a+d)).abs.sub (integrable_slope_sub a).abs).sub
    (((integrable_const _).indicator h).sub (integrable_const _))

theorem area {B : Set ℝ} (h : MeasurableSet B) (a d : ℝ)
    (hm : slopeVol.real B = (1+a/√(1+a^2))/2) :
    (∫ s, err B a d s ∂slopeVol) ≤ d^2/2 := by
  have i : Integrable (B.indicator (fun _ => 2*d)) slopeVol :=
    (integrable_const _).indicator h
  have e : (∫ s, B.indicator (fun _ => 2*d) s - d ∂slopeVol) = a/√(1+a^2)*d := by
    rw [integral_sub i (integrable_const _), integral_indicator h]
    simp [hm]
    ring
  unfold err
  have i₁ : Integrable (fun s => |a+d-s|-|a-s|) slopeVol :=
    (integrable_slope_sub (a+d)).abs.sub (integrable_slope_sub a).abs
  have i₂ : Integrable (fun s => B.indicator (fun _ => 2*d) s - d) slopeVol :=
    i.sub (integrable_const _)
  rw [integral_sub i₁ i₂, integral_sub (integrable_slope_sub (a+d)).abs
      (integrable_slope_sub a).abs,integral_abs_sub,integral_abs_sub,e]
  exact tangent a d

theorem side {B : Set ℝ} {a : ℝ} (lo : Set.Iio a ⊆ B) (hi : B ⊆ Set.Iic a) (d s : ℝ) :
    err B a d s = if s ∈ B then |a+d-s| - (a+d-s) else |a+d-s| + (a+d-s) := by
  unfold err
  split
  · rename_i h
    rw [Set.indicator_of_mem h,abs_of_nonneg (sub_nonneg.mpr (show s ≤ a from hi h))]
    ring
  · rename_i h
    have hs : a ≤ s := le_of_not_gt (fun z => h (lo z))
    rw [Set.indicator_of_notMem h,abs_of_nonpos (sub_nonpos.mpr hs)]
    ring

end
end Erdos366.CarryCut
