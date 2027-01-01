import E59Log
import E59Tilt
import E59Slice

namespace Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Each letter's deviation from uniform is controlled by the size of
the entire histogram class. This includes absent letters. -/
theorem frequency {D : Type} [Fintype D] [Nonempty D] {k : ℕ} (hk : 0 < k)
    {h : D → Fin (k+1)} (hh : (wordsOf h).Nonempty) (d : D) :
    ((h d).val / (k:ℝ) - (Fintype.card D:ℝ)⁻¹)^2/4 ≤
      Real.log (Fintype.card D) - Real.log (wordsOf h).card / k := by
  let p := (h d).val / (k:ℝ)
  let u := (Fintype.card D:ℝ)⁻¹
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hk)).mpr ?_⟩
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (h d).isLt)
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨inv_nonneg.mpr (Nat.cast_nonneg _), inv_le_one_of_one_le₀ ?_⟩
    exact_mod_cast Fintype.card_pos (α := D)
  have hb : |(p-u)/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2,hu.1,hu.2]
  have hhist (w) (hw : w ∈ wordsOf h) : hist w = h :=
    (Finset.mem_filter.mp hw).2
  exact (log_gain hp hu).trans (tilt hk hh hhist d hb)

/-- Conditional frequency estimate in the rear scale R. The geometric
deficit bound is a separate hypothesis. -/
theorem frequency_bound {D : Type} [Fintype D] [Nonempty D] {k : ℕ} (hk : 0 < k)
    {h : D → Fin (k+1)} (hh : (wordsOf h).Nonempty) {R K : ℝ} (hR : 0 < R)
    (hcost : R * (Real.log (Fintype.card D) - Real.log (wordsOf h).card / k) ≤
      2*K + 1/R) (d : D) :
    |(h d).val / (k:ℝ) - (Fintype.card D:ℝ)⁻¹| ≤ 2 * Real.sqrt ((2*K + 1/R)/R) := by
  have he := (frequency hk hh d).trans ((le_div_iff₀' hR).mpr hcost)
  rw [← Real.sqrt_sq_eq_abs]
  calc
    _ ≤ Real.sqrt (4 * ((2*K + 1/R)/R)) := Real.sqrt_le_sqrt (by linarith only [he])
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_eq_rpow]; norm_num [← Real.sqrt_eq_rpow]

end
end Erdos366.Empirical
