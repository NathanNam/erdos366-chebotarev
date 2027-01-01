import Mathlib.MeasureTheory.Function.Floor
import PulseSpectrum
import PulsePNTFinal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Filter FiniteSource
open scoped Topology

theorem full_agrees (d : Pulse M) {X t : ℝ} (h : t < X) (a : ℕ) :
    pulseTable d X a t = fullPulse d a t := by
  simp [fullPulse,pulseTable,truncatedAt,Set.mem_Ico,h]

theorem full_integrable (d : Pulse M) (a : ℕ) :
    IntegrableOn (fun t => (fullPulse d a t:ℝ)/t^2) (Set.Ioi 1) := by
  have hm : Measurable (fun t => (fullPulse d a t:ℝ)/t^2) := by
    simp only [fullPulse,pulseTable,truncatedAt,Set.mem_Ico,lt_add_iff_pos_right,
      zero_lt_one,and_true,carryAt,shifted]
    refine Measurable.div ?_ (by fun_prop)
    apply (measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp
    apply Measurable.ite measurableSet_Ici _ measurable_const
    apply (measurable_of_countable (f := Int.toNat)).comp
    apply Measurable.sub
    · apply Measurable.sub <;> apply Measurable.floor <;> fun_prop
    · apply Measurable.floor
      fun_prop
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    zero_lt_one) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hle : fullPulse d a t ≤ 1 := truncated_binary _ _ _ _ _ _ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity), Real.rpow_neg ht0.le,
    Real.rpow_two,← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)

theorem mass_cut (d : Pulse M) (a : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    (∫ t in Set.Ioi (0:ℝ), (pulseTable d x a t:ℝ)/t^2) =
      ∫ t in (1:ℝ)..x, (fullPulse d a t:ℝ)/t^2 := by
  rw [intervalIntegral.integral_of_le hx,← integral_Ico_eq_integral_Ioc]
  trans ∫ t in Set.Ico (1:ℝ) x, (pulseTable d x a t:ℝ)/t^2
  · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ h => zero_lt_one.trans_le h.1)
    intro t ht
    simp [pulseTable,truncatedAt,ht.2]
  · apply setIntegral_congr_fun measurableSet_Ico
    exact fun t ht => by rw [full_agrees d ht.2]

theorem mass_converges (d : Pulse M) :
    ∃ L : ℝ, Tendsto (fun x : ℝ => tableR M (pulseTable d x)) atTop (𝓝 L) := by
  let u (a : ℕ) (t : ℝ) := (fullPulse d a t:ℝ)/t^2
  refine ⟨avg M (fun a => ∫ t in Set.Ioi (1:ℝ), u a t),?_⟩
  unfold tableR avg
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro a _
  apply (intervalIntegral_tendsto_integral_Ioi 1 (full_integrable d a)
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (mass_cut d a x hx).symm

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.full_agrees
#print axioms Reflection.full_integrable
#print axioms Reflection.mass_cut
#print axioms Reflection.mass_converges
