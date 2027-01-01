import ProgMassBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

open scoped ArithmeticFunction.vonMangoldt

def inLayer (M : ℕ) (Y : Profile ℕ) (q : ℕ) (v : ℝ) :=
  Λ q / (q:ℝ)^2 * meanDensity M Y (v/q)

def outLayer (M : ℕ) (Y : Profile ℕ) (R : ℝ) (q : ℕ) (w : ℝ) :=
  Λ q / (q:ℝ) * (Set.Iic (R/q)).indicator (meanDensity M Y) w

theorem inLayer_int (hy : TableStep M grid Y) (q : ℕ) (R : ℝ) :
    IntegrableOn (inLayer M Y q) (Set.Ico (1:ℝ) R) := by
  by_cases hq : q = 0
  · unfold inLayer
    simp [hq]
  have hp : 0 < (q:ℝ) := by positivity
  have hi := (integrableOn_Ioi_comp_mul_right_iff (meanDensity M Y) 0 (inv_pos.mpr hp)).mpr
    (by rw [zero_mul]; exact meanDensity_int hy)
  unfold inLayer
  simp only [div_eq_mul_inv]
  exact (hi.mono_set (fun _ hv => zero_lt_one.trans_le hv.1)).const_mul _

theorem outLayer_int (hy : TableStep M grid Y) (R : ℝ) (q : ℕ) :
    IntegrableOn (outLayer M Y R q) (Set.Ico (1:ℝ) 192) := by
  have hi := (meanDensity_int hy).indicator (measurableSet_Iic (a:=R/(q:ℝ)))
  exact (hi.mono_set (fun _ hv => zero_lt_one.trans_le hv.1)).const_mul _

theorem meanDensity_window (hy : TableStep M grid Y) (u : ℝ) :
    (∫ w in Set.Ico (1:ℝ) 192, (Set.Iic u).indicator (meanDensity M Y) w) =
      ∫ w in Set.Ioc (0:ℝ) u, meanDensity M Y w := by
  have e : (∫ w in Set.Ioi (0:ℝ), (Set.Iic u).indicator (meanDensity M Y) w) =
      ∫ w in Set.Ico (1:ℝ) 192, (Set.Iic u).indicator (meanDensity M Y) w := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hw => zero_lt_one.trans_le hw.1) ?_
    rintro w ⟨hw,ho⟩
    simp [Set.indicator,meanDensity_off hy hw ho]
  rw [← e,setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic]

theorem meanDensity_scale (hy : TableStep M grid Y) {R : ℝ} (hR : 0 < R)
    {z : ℝ} (hz : 1 ≤ z) :
    (∫ v in Set.Ico (1:ℝ) R, meanDensity M Y (v/z)) =
      z * ∫ w in Set.Ioc (0:ℝ) (R/z), meanDensity M Y w := by
  have hz' := zero_lt_one.trans_le hz
  have e : (∫ v in Set.Ioo (0:ℝ) R, meanDensity M Y (v/z)) =
      ∫ v in Set.Ico (1:ℝ) R, meanDensity M Y (v/z) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (fun _ hv => ⟨zero_lt_one.trans_le hv.1,hv.2⟩) ?_
    rintro v ⟨hv,ho⟩
    have hv' : v < 1 := lt_of_not_ge (fun h => ho ⟨h,hv.2⟩)
    exact meanDensity_off hy (div_pos hv.1 hz')
      (fun h => ((div_lt_one hz').mpr (hv'.trans_le hz)).not_ge h.1)
  rw [← e,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_comp_div _ hz'.ne',zero_div,smul_eq_mul,
    intervalIntegral.integral_of_le (div_pos hR hz').le]

theorem layer_equality (hy : TableStep M grid Y) {R : ℝ} (hR : 0 < R) (q : ℕ) :
    (∫ v in Set.Ico (1:ℝ) R, inLayer M Y q v) =
      ∫ w in Set.Ico (1:ℝ) 192, outLayer M Y R q w := by
  by_cases hq : q = 0
  · simp [inLayer,outLayer,hq]
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hp' := zero_lt_one.trans_le hp
  unfold inLayer outLayer
  rw [integral_const_mul,integral_const_mul,meanDensity_scale hy hR hp,meanDensity_window hy]
  field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms inLayer
#print axioms outLayer
#print axioms inLayer_int
#print axioms outLayer_int
#print axioms meanDensity_window
#print axioms meanDensity_scale
#print axioms layer_equality
