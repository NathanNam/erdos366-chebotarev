import R68PartitionBase

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory
open OAI.NumberTheory.Beal.Profile
open Erdos366.Columns

variable {q x : ℝ} {i j : ℤ} {f : ℝ → ℝ} {b : Set ℝ}

/-- Height restricted to one geometric interval before moving frequencies. -/
def piece (q : ℝ) (s : ℤ) (f : ℝ → ℝ) :=
  (Ico (q^s) (q^(s+1 : ℤ))).indicator f

/-- Height in the fundamental interval after moving frequencies. -/
def slice (q : ℝ) (s : ℤ) (f : ℝ → ℝ) :=
  (Ico (1:ℝ) q).indicator (fun r => f (q^s*r))

theorem base_band (_hq : 1 < q) : IsBand (Ico 1 q) :=
  isBand_Ico zero_lt_one _

theorem base_simple (hq : 1 < q) : SimpleBand q (Ico 1 q) :=
  Rho.simple_of_range hq zero_lt_one (by rw [mul_one])

theorem cut_window (hb : MeasurableSet b) (hf : Window 0 f) :
    Window 0 (b.indicator f) := by
  refine hf.of_le (hf.measurable.indicator hb) ?_ ?_
  · intro r hr
    by_cases h : r ∈ b
    · rw [indicator_of_mem h]
      exact hf.le hr
    · rw [indicator_of_notMem h]
  · intro r hr
    by_cases h : r ∈ b
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact hf.le hr

theorem piece_window (_hq : 1 < q) (s : ℤ) (hf : Window 0 f) :
    Window 0 (piece q s f) :=
  cut_window measurableSet_Ico hf

theorem slice_window (hq : 1 < q) (s : ℤ) (hf : Window 0 f) :
    Window 0 (slice q s f) :=
  cut_window measurableSet_Ico (hf.dilate (zpow_pos (zero_lt_one.trans hq) s))

theorem piece_iff (hq : 1 < q) (s : ℤ) (r : ℝ) :
    q^s*r ∈ Ico (q^s) (q^(s+1 : ℤ)) ↔ r ∈ Ico 1 q := by
  have hp := zpow_pos (zero_lt_one.trans hq) s
  rw [mem_Ico, mem_Ico, zpow_add₀ (zero_lt_one.trans hq).ne', zpow_one,
    mul_lt_mul_iff_right₀ hp]
  exact and_congr (by simpa using (show q^s * 1 ≤ q^s * r ↔ 1 ≤ r from mul_le_mul_iff_right₀ hp)) Iff.rfl

theorem slice_eq (hq : 1 < q) (s : ℤ) (f : ℝ → ℝ) :
    slice q s f = fun r => piece q s f (q^s*r) := by
  funext r
  by_cases h : r ∈ Ico 1 q
  · rw [slice, indicator_of_mem h, piece, indicator_of_mem ((piece_iff hq s r).mpr h)]
  · rw [slice, indicator_of_notMem h, piece,
      indicator_of_notMem (mt (piece_iff hq s r).mp h)]

theorem slice_area (hq : 1 < q) (s : ℤ) (f : ℝ → ℝ) :
    (∫ x, slice q s f x ∂logHaar) = ∫ x, piece q s f x ∂logHaar := by
  rw [slice_eq hq s f, logHaar_integral_mul (zpow_pos (zero_lt_one.trans hq) s)]

end
end Erdos366.Sep
