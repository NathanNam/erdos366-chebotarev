import CorrAxisL2
import CorrPoint

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {M a b : ℕ} {X Y : Profile ℕ}

theorem axis_bound (h : SmallAt X a) (w : ℝ) :
    ‖axis X a w‖ ≤ (Set.Ici (0:ℝ)).indicator (fun z => Real.exp ((-1/2)*z)) w := by
  rw [Real.norm_eq_abs,abs_of_nonneg (axis_nonneg ..)]
  by_cases hw : 0 ≤ w
  · rw [Set.indicator_of_mem (show w ∈ Set.Ici (0:ℝ) from hw),axis,
      show (-1/2:ℝ)*w = -w/2 by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (by exact_mod_cast h.1 _ (Real.exp_pos w))
  · rw [Set.indicator_of_notMem (show w ∉ Set.Ici (0:ℝ) from hw),axis,
      h.2 _ (Real.exp_pos w) (Real.exp_lt_one_iff.mpr (lt_of_not_ge hw)),Nat.cast_zero,mul_zero]

theorem axis_integrable (h : SmallAt X a) (h2 : MemLp (axis X a) 2 volume) :
    Integrable (axis X a) := by
  have h1 : IntegrableOn (fun w : ℝ => Real.exp ((-1/2)*w)) (Set.Ici (0:ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0)
  exact Integrable.mono' (h1.integrable_indicator measurableSet_Ici)
    h2.aestronglyMeasurable (Eventually.of_forall (axis_bound h))

theorem pulse_axis_integrable (d : Pulse M) (a : ℕ) :
    Integrable (axis (fullPulse d) a) :=
  axis_integrable (small_pulse d a) (pulse_axis_memLp d a)

theorem test_axis_integrable (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s))
    (ha : a ∈ Ico 1 M) : Integrable (axis (tableBit s) a) :=
  axis_integrable (small_test s hs ha) (table_axis_memLp hs ha)

theorem axis_shifted_product (hx : Integrable (axis X a)) (hy : SmallAt Y b)
    (hy2 : MemLp (axis Y b) 2 volume) (t : ℝ) :
    Integrable (fun w : ℝ => axis X a w * axis Y b (w-t)) := by
  have hp : MeasurePreserving (fun w : ℝ => w-t) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)
  apply hx.mul_bdd (c:=1) (hy2.aestronglyMeasurable.comp_quasiMeasurePreserving
    hp.quasiMeasurePreserving)
  filter_upwards with w
  rw [Function.comp_apply]
  refine (axis_bound hy (w-t)).trans ?_
  by_cases h : 0 ≤ w-t
  · rw [Set.indicator_of_mem (show w-t ∈ Set.Ici (0:ℝ) from h),Real.exp_le_one_iff]
    linarith
  · rw [Set.indicator_of_notMem (show w-t ∉ Set.Ici (0:ℝ) from h)]
    exact zero_le_one

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms axis_bound
#print axioms axis_integrable
#print axioms pulse_axis_integrable
#print axioms test_axis_integrable
#print axioms axis_shifted_product
