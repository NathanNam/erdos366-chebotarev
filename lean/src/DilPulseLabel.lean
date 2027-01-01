import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

def labelShift (d : Pulse M) (b : ℕ) (v : ℝ) := tableSample (fullPulse d) v b - 1/2

theorem label_below (d : Pulse M) (b : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    IntervalIntegrable (labelShift d b) volume 0 x ∧
    (∫ v in (0:ℝ)..x, labelShift d b v) = -x/2 := by
  have he : Set.EqOn (labelShift d b) (fun _ => (-1/2:ℝ)) (Set.Ico 0 x) := by
    intro v hv
    have h : ¬ 1 ≤ v := (hv.2.trans_le hx1).not_ge
    simp [labelShift,tableSample,fullPulse,pulseTable,truncatedAt,Set.mem_Ico,h,neg_div]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hx]
    exact ((intervalIntegrable_iff_integrableOn_Ico_of_le hx).mp
      (intervalIntegrable_const (c := (-1/2:ℝ)))).congr_fun he.symm measurableSet_Ico
  · rw [intervalIntegral.integral_of_le hx,← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico he, setIntegral_const, Real.volume_real_Ico_of_le hx,
      smul_eq_mul]
    ring

theorem label_ready (hl : 2 < M) (d : Pulse M) (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (labelShift d b) volume 0 x ∧
    |∫ v in (0:ℝ)..x, labelShift d b v| ≤ (pulseDeviation d + 1) * min x 1 := by
  have hn := pulseDeviation_nonneg hl d
  rcases le_total x 1 with hx1|hx1
  · obtain ⟨hi,he⟩ := label_below d b hx hx1
    refine ⟨hi,?_⟩
    rw [he,abs_div,abs_neg,abs_of_nonneg hx,abs_of_pos (by norm_num : (0:ℝ)<2),min_eq_left hx1]
    nlinarith
  · obtain ⟨hi,he⟩ := label_below d b zero_le_one le_rfl
    have hj : IntervalIntegrable (labelShift d b) volume 1 x := by
      apply (labelOsc_interval hl d b 1 x).congr
      intro v hv
      rw [Set.uIoc_of_le hx1] at hv
      exact labelOsc_eq d b hv.1.le
    have h : (∫ v in (1:ℝ)..x, labelShift d b v) = ∫ v in (1:ℝ)..x, labelOsc d b v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hx1] at hv
      exact (labelOsc_eq d b hv.1).symm
    refine ⟨hi.trans hj,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,he,h,min_eq_right hx1,mul_one]
    refine (abs_add_le _ _).trans ?_
    norm_num
    linarith [labelOsc_bound hl d b 1 x]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms labelShift
#print axioms label_below
#print axioms label_ready
