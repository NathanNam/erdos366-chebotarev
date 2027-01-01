import OAI.NumberTheory.Beal.Profile.Band

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile MeasureTheory
variable {s : Set ℝ} {x y : ℝ}

def level (s : Set ℝ) (y : ℝ) : ℝ → ℝ := s.indicator (fun u => y / u)
def width (s : Set ℝ) : ℝ := ∫ r in s, r⁻¹ ∂logHaar

theorem level_window (hs : IsBand s) (hy : 0 ≤ y) : Window 0 (level s y) := by
  obtain ⟨b,hb,hb'⟩ := hs.lower
  refine hs.window ((measurable_const.div measurable_id').indicator hs.measurable)
    (fun _ _ hr => indicator_of_notMem hr _) ?_ (y / b) ?_
  · intro u hu
    rw [level,indicator_of_mem hu]
    exact div_nonneg hy (hs.pos hu).le
  · intro u hu
    rw [level,indicator_of_mem hu]
    exact div_le_div_of_nonneg_left hy hb (hb' hu)

theorem area (hs : IsBand s) (y : ℝ) :
    (∫ r, level s y r ∂logHaar) = y * width s := by
  rw [level,integral_indicator hs.measurable,width]
  simp only [div_eq_mul_inv,integral_const_mul]

theorem level_energy (s : Set ℝ) (hy : 0 ≤ y) (r : ℝ) (hr : 0 < r) :
    r * level s y r ≤ y := by
  by_cases h : r ∈ s
  · rw [level,indicator_of_mem h,mul_div_cancel₀ _ hr.ne']
  · rw [level,indicator_of_notMem h,mul_zero]
    exact hy

theorem level_mono (s : Set ℝ) (h : y ≤ x) (r : ℝ) (hr : 0 < r) :
    level s y r ≤ level s x r := by
  by_cases ha : r ∈ s
  · simp only [level,indicator_of_mem ha]
    exact div_le_div_of_nonneg_right h hr.le
  · simp [level,ha]

theorem level_shift (s : Set ℝ) (hy : 0 ≤ y) (h : y ≤ x) (r : ℝ) (hr : 0 < r) :
    level s (x-y) r = max 0 (level s x r - y/r) := by
  by_cases ha : r ∈ s
  · simp only [level,indicator_of_mem ha]
    rw [← sub_div,max_eq_right (div_nonneg (sub_nonneg.mpr h) hr.le)]
  · simp only [level,indicator_of_notMem ha]
    rw [max_eq_left (sub_le_self _ (div_nonneg hy hr.le))]

end
end Erdos366.Columns
