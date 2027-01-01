import ProgEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def floorDensity (a v : ℝ) := (⌊a*v⌋₊:ℝ)/v^2

def floorInt (a R : ℝ) := ∫ v in Set.Ico (1:ℝ) R, floorDensity a v

theorem floorDensity_measurable (a : ℝ) : Measurable (floorDensity a) := by
  apply Measurable.div _ (measurable_id.pow_const 2)
  exact (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    (measurable_const.mul measurable_id).nat_floor

theorem floor_int {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R) :
    IntegrableOn (floorDensity a) (Set.Ico 1 R) := by
  apply IntegrableOn.of_bound measure_Ico_lt_top (floorDensity_measurable a).aestronglyMeasurable R
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  have h1 : 1 ≤ v := hv.1
  have hp := zero_lt_one.trans_le h1
  rw [floorDensity,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans _ hR
  rw [div_le_one (by positivity)]
  exact (Nat.floor_le (mul_pos ha hp).le).trans
    ((mul_le_of_le_one_left hp.le ha1).trans (by nlinarith))

/-- Scaling moves the lower endpoint to a. The omitted interval [a,1) contributes zero. -/
theorem floor_scale {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R) :
    floorInt a R = a * floorInt 1 (a*R) := by
  have hAR : a ≤ a*R := le_mul_of_one_le_right ha.le hR
  have hsub : (∫ t in Set.Ico a (a*R), floorDensity 1 t) = floorInt 1 (a*R) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
      (Set.Ico_subset_Ico ha1 le_rfl)
    intro t ht
    have ht1 : t < 1 := lt_of_not_ge (fun h => ht.2 ⟨h,ht.1.2⟩)
    rw [floorDensity,one_mul,Nat.floor_eq_zero.mpr ht1,Nat.cast_zero,zero_div]
  calc
    _ = ∫ v in Set.Ico (1:ℝ) R, a * (a * floorDensity 1 (a*v)) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro v hv
      have hp := zero_lt_one.trans_le hv.1
      change floorDensity a v = a * (a * floorDensity 1 (a*v))
      simp only [floorDensity,one_mul]
      field_simp
    _ = _ := by
      rw [integral_const_mul,integral_const_mul,integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hR,intervalIntegral.integral_comp_mul_left
          (floorDensity 1) ha.ne',mul_one,smul_eq_mul,← mul_assoc a a⁻¹,mul_inv_cancel₀ ha.ne',
          one_mul, intervalIntegral.integral_of_le hAR,← integral_Ico_eq_integral_Ioc,hsub]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms floorDensity
#print axioms floorInt
#print axioms floorDensity_measurable
#print axioms floor_int
#print axioms floor_scale
