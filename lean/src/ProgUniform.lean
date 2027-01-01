import ProgUniformBound

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Global366.PulsePNT

variable {M : ℕ} {Y : Profile ℕ}

theorem centeredWeight_int (h : ScalarInput) (hg : TableStep M grid Y) :
    ∀ᶠ R : ℝ in atTop,
      IntegrableOn (fun w => centeredWeight R w * massWeight M Y w) (Set.Ico (1:ℝ) 192) := by
  filter_upwards [centeredWeight_bound h] with R hR
  apply (massWeight_int hg).integrable.bdd_mul
    (c:=‖-Real.eulerMascheroniConstant‖ + 1 + Real.log 192)
    (centeredWeight_measurable R).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
  exact hR w hw

theorem centeredWeight_integral_limit (h : ScalarInput) (hg : TableStep M grid Y) :
    Tendsto (fun R : ℝ => ∫ w in Set.Ico (1:ℝ) 192, centeredWeight R w * massWeight M Y w)
      atTop (𝓝 (-Real.eulerMascheroniConstant * tableR M Y - testMoment M Y)) := by
  have hl : (∫ w in Set.Ico (1:ℝ) 192,
      (-Real.eulerMascheroniConstant - Real.log w) * massWeight M Y w) =
      -Real.eulerMascheroniConstant * tableR M Y - testMoment M Y := by
    simp_rw [sub_mul]
    rw [integral_sub ((massWeight_int hg).integrable.const_mul _) (moment_int hg),
      integral_const_mul,massWeight_value hg]
    rfl
  rw [← hl]
  let C := ‖-Real.eulerMascheroniConstant‖ + 1 + Real.log 192
  refine tendsto_integral_filter_of_dominated_convergence (fun w => C * ‖massWeight M Y w‖)
    ?_ ?_ ((massWeight_int hg).integrable.norm.const_mul C) ?_
  · filter_upwards [centeredWeight_int h hg] with R hR
    exact hR.aestronglyMeasurable
  · filter_upwards [centeredWeight_bound h] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hR w hw) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
    exact (centeredWeight_limit h (zero_lt_one.trans_le hw.1)).mul_const _

/-- The centering subtracts log R times the mass, leaving both the Euler
constant term and the negative logarithmic moment of the fixed test. -/
theorem test_uniform (h : Global366.PulsePNT.ScalarInput) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) :
    Tendsto (fun R : ℝ => (∫ w in Set.Ico (1:ℝ) 192,
      Global366.PulsePNT.harmonic (R/w) * (avg M (tableSample (tableBit s) w) / w^2)) -
      Real.log R * tableR M (tableBit s)) atTop
      (𝓝 (-Real.eulerMascheroniConstant * tableR M (tableBit s) - testMoment M (tableBit s))) := by
  apply (centeredWeight_integral_limit h hg).congr'
  filter_upwards [centeredWeight_int h hg] with R hR
  have hi := (massWeight_int hg).integrable.const_mul (Real.log R)
  have he (w : ℝ) : Global366.PulsePNT.harmonic (R/w) *
      (avg M (tableSample (tableBit s) w) / w^2) =
      centeredWeight R w * massWeight M (tableBit s) w +
      Real.log R * massWeight M (tableBit s) w := by
    rw [centeredWeight,sub_mul,sub_add_cancel]
    rfl
  simp_rw [he]
  rw [integral_add hR hi,integral_const_mul,massWeight_value hg,add_sub_cancel_right]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms centeredWeight_int
#print axioms centeredWeight_integral_limit
#print axioms test_uniform
