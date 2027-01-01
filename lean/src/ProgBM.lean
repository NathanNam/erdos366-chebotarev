import ProgBase
import BandPrimitiveMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import PulseMeshAvg

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {M : ℕ}

/-- The centered B term is the logarithmically weighted mean oscillation.
The upper endpoint is excluded to match the finite pulse. -/
theorem pulse_B_eq (hl : 2 < M) (d : Pulse M) {R : ℝ} (hR : 192 ≤ R) :
    tableB M (pulseTable d R) - Real.log R / 2 =
    ∫ t in (1:ℝ)..R, (1/t)*meanOsc d t := by
  obtain ⟨D,h0,h1,hd,_⟩ := two_pulse_mesh hl d d hR
  have h1R : 1 ≤ R := by linarith
  have hR0 := zero_lt_one.trans_le h1R
  have hB := tableB_avg_integrable h0 hd
  rw [h1] at hB
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h1R]
    exact continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans_le ht.1).ne')
  have he : Real.log R / 2 = ∫ t in Set.Ico (1:ℝ) R, t⁻¹/2 := by
    rw [integral_div,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h1R,
      integral_inv_of_pos zero_lt_one hR0,div_one]
  have hI := ((intervalIntegrable_iff_integrableOn_Ico_of_le h1R).mp hi).integrable.div_const 2
  rw [tableB_avg h0 hd,h1,he,← integral_sub hB hI,intervalIntegral.integral_of_le h1R,
    ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  have ha : tableSample (pulseTable d R) t = tableSample (fullPulse d) t :=
    funext (fun a => by simp only [tableSample,full_agrees d ht.2])
  dsimp only
  rw [meanOsc_eq hl d ht.1,ha]
  ring

/-- A single use of the second mean-value theorem gives the tail estimate. -/
theorem meanOsc_recip (hl : 2 < M) (d : Pulse M) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (1/t)*meanOsc d t) volume a b ∧
      |∫ t in a..b, (1/t)*meanOsc d t| ≤ pulseDeviation d/a := by
  have hi := meanOsc_interval hl d a b
  have hp := zero_lt_one.trans_le ha
  constructor
  · refine hi.continuousOn_mul ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id (fun _ ht => (hp.trans_le ht.1).ne')
  have hw : AntitoneOn (fun t : ℝ => 1/t) (Set.Icc a b) := by
    intro x hx y _ hxy
    exact one_div_le_one_div_of_le (hp.trans_le hx.1) hxy
  obtain ⟨c,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hab
    (show 0 ≤ 1/b by have := hp.trans_le hab; positivity) hw hi
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 1/a by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (meanOsc_bound hl d a c)
    (by positivity : 0 ≤ 1/a)) (by rw [one_div,inv_mul_eq_div])

theorem pulse_B_rate (hl : 2 < M) (d : Pulse M) :
    ∃ L : ℝ, Tendsto (fun R : ℝ => tableB M (pulseTable d R) - Real.log R / 2) atTop (𝓝 L) ∧
      ∀ R : ℝ, 192 ≤ R →
        |tableB M (pulseTable d R) - Real.log R/2 - L| ≤ pulseDeviation d/R := by
  let f (R : ℝ) := ∫ t in (1:ℝ)..R, (1/t)*meanOsc d t
  have hd (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : dist (f b) (f a) ≤ pulseDeviation d/a := by
    unfold f
    rw [Real.dist_eq,← intervalIntegral.integral_add_adjacent_intervals
      (meanOsc_recip hl d le_rfl ha).1 (meanOsc_recip hl d ha hab).1,add_sub_cancel_left]
    exact (meanOsc_recip hl d ha hab).2
  have lim : ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchySeq_iff'.mpr ?_)
    intro ε hε
    let a := max 1 (pulseDeviation d/ε + 1)
    have ha : 1 ≤ a := le_max_left _ _
    have he : pulseDeviation d/a < ε := by
      rw [div_lt_iff₀ (zero_lt_one.trans_le ha),mul_comm ε,← div_lt_iff₀ hε]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    exact ⟨a,fun b hb => (hd a b ha hb).trans_lt he⟩
  obtain ⟨L,hL⟩ := lim
  refine ⟨L,hL.congr' ?_,fun R hR => ?_⟩
  · filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
    exact (pulse_B_eq hl d hR).symm
  · rw [pulse_B_eq hl d hR,← Real.dist_eq,dist_comm]
    apply le_of_tendsto (hL.dist (tendsto_const_nhds (x := f R)))
    filter_upwards [eventually_ge_atTop R] with b hb
    exact hd R b (by linarith) hb

theorem pulse_B_limit {M : ℕ} (hl : 2 < M) (d : Pulse M) :
    ∃ L : ℝ, Tendsto (fun R : ℝ => tableB M (pulseTable d R) - Real.log R / 2) atTop (𝓝 L) := by
  obtain ⟨L,hL,_⟩ := pulse_B_rate hl d
  exact ⟨L,hL⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pulse_B_eq
#print axioms meanOsc_recip
#print axioms pulse_B_rate
#print axioms pulse_B_limit
