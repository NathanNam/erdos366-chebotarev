import CorrWitnessCore

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {M : ℕ}

theorem pulse_jumps (d : Pulse M) (b : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    (fullPulse d b v:ℝ) =
      jumpCount (largeSlope d) (shiftPhase d b) v -
      jumpCount (smallSlope d) (shiftPhase d b) v -
      jumpCount (largeSlope d - smallSlope d) 0 v := by
  have h := labelOsc_eq d b hv
  simp only [tableSample,labelOsc,saw,Int.fract] at h
  unfold jumpCount
  linarith only [h]

theorem variation_pulse (hm : 2 < M) (d : Pulse M) (b : ℕ) :
    Variation (fullPulse d) b := by
  obtain ⟨hs,hd⟩ := pulse_slopes hm d
  have hl : 0 ≤ largeSlope d := by linarith only [hs,hd]
  let A := jumpCount (largeSlope d) (shiftPhase d b)
  let B := jumpCount (smallSlope d) (shiftPhase d b)
  let C := jumpCount (largeSlope d - smallSlope d) 0
  have hA : Monotone A := jumpCount_mono hl _
  have hB : Monotone B := jumpCount_mono hs.le _
  have hC : Monotone C := jumpCount_mono hd.le _
  let W := fun v => 1 + (A v-A 1) + (B v-B 1) + (C v-C 1)
  apply Variation.of_count (small_pulse d b) W (4 + 2*largeSlope d)
  · intro x y h
    unfold W
    linarith only [hA h,hB h,hC h]
  · positivity
  · simp [W]
  · intro v hv
    unfold W A B C
    linarith only [jumpCount_upper hl (shiftPhase d b) v,
      jumpCount_upper hs.le (shiftPhase d b) v,jumpCount_upper hd.le 0 v,hv]
  · intro x y hx hxy
    have he (t : ℝ) (ht : 1 ≤ t) : (fullPulse d b t:ℝ) = A t - B t - C t :=
      pulse_jumps d b ht
    rw [he y (hx.trans hxy),he x hx,abs_le]
    unfold W
    constructor <;> linarith only [hA hxy,hB hxy,hC hxy]

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms pulse_jumps
#print axioms variation_pulse
