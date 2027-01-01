import L211Newton

namespace Erdos366.Empirical

set_option autoImplicit false

/-- For the one-letter weight 1+b with b=(p-u)/2, the elementary
lower tangent estimate on the reciprocal gives the required gain.
The key inequality p ≤ 1+b covers negative b as well. -/
theorem log_gain {p u : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (p-u)^2/4 ≤ p * Real.log (1+(p-u)/2) - Real.log (1+u*((p-u)/2)) := by
  let b := (p-u)/2
  have hb : -(1:ℝ)/2 ≤ b := by unfold b; linarith only [hp.1, hu.2]
  have hpos : 0 < 1 + b := by linarith only [hb]
  have hupos : 0 < 1 + u*b := by
    linarith only [mul_le_mul_of_nonneg_left hb hu.1, hu.2]
  have hpb : p ≤ 1 + b := by unfold b; linarith only [hp.2, hu.2]
  calc
    (p-u)^2/4 = (p-u)*b - b^2 := by unfold b; ring
    _ ≤ (p-u)*b - p/(1+b)*b^2 := by
      exact sub_le_sub le_rfl (mul_le_of_le_one_left (sq_nonneg b) ((div_le_one hpos).mpr hpb))
    _ = p * (1 - (1+b)⁻¹) - ((1+u*b) - 1) := by field_simp; ring
    _ ≤ p * Real.log (1+b) - Real.log (1+u*b) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hpos) hp.1)
        (Real.log_le_sub_one_of_pos hupos)

end Erdos366.Empirical
