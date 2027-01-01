import BandPrimitiveFirst

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Reflection
variable {M : ℕ}

open FiniteSource

def smallSlope (d : Pulse M) : ℝ := 1 / ((M:ℝ)*d.r)
def largeSlope (d : Pulse M) : ℝ := 1 / ((M:ℝ)*d.l)
def shiftPhase (d : Pulse M) (i : ℕ) : ℝ := 1 - (↑(d.a*i%M):ℝ)/M

theorem pulse_slopes (hm : 2 < M) (d : Pulse M) :
    0 < smallSlope d ∧ 0 < largeSlope d - smallSlope d := by
  have hM : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hL : 0 < d.l := zero_lt_one.trans_le d.lower
  have hR : 0 < d.r := hL.trans d.width
  unfold smallSlope largeSlope
  refine ⟨by positivity,sub_pos.mpr ?_⟩
  exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left d.width hM)

def labelOsc (d : Pulse M) (i : ℕ) (t : ℝ) :=
  saw (smallSlope d*t+shiftPhase d i) + saw ((largeSlope d-smallSlope d)*t+0)
    - saw (largeSlope d*t+shiftPhase d i)

theorem labelOsc_eq (d : Pulse M) (i : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    labelOsc d i t = tableSample (fullPulse d) t i - 1/2 := by
  let j : ℝ := (↑(d.a*i%M):ℝ)
  have hcast : ((carryAt M j d.l d.r t).toNat:ℝ) = (↑(carryAt M j d.l d.r t):ℝ) := by
    rcases carry_binary M j d.l d.r t with h|h <;> rw [h] <;> norm_num
  have ht' : t ∈ Set.Ico 1 (t+1) := ⟨ht, by linarith⟩
  simp only [tableSample, fullPulse, pulseTable, truncatedAt, ite_eq_left ht']
  rw [hcast]
  have ht₁ : smallSlope d*t = t/((M:ℝ)*d.r) := by unfold smallSlope; ring
  have ht₂ : largeSlope d*t = t/((M:ℝ)*d.l) := by unfold largeSlope; ring
  simp only [labelOsc, sub_mul, ht₁, ht₂, add_zero, saw, Int.fract, carryAt, shifted, shiftPhase, j,
    Int.cast_sub]
  ring

def pulseDeviation (d : Pulse M) : ℝ :=
  (smallSlope d)⁻¹/8 + (largeSlope d - smallSlope d)⁻¹/8 + (largeSlope d)⁻¹/8

theorem pulseDeviation_nonneg (hm : 2 < M) (d : Pulse M) : 0 ≤ pulseDeviation d := by
  obtain ⟨hs,hd⟩ := pulse_slopes hm d
  have hl : 0 < largeSlope d := by linarith
  unfold pulseDeviation
  positivity

theorem labelOsc_interval (hm : 2 < M) (d : Pulse M) (i : ℕ) (a b : ℝ) :
    IntervalIntegrable (labelOsc d i) volume a b := by
  obtain ⟨hs,hd⟩ := pulse_slopes hm d
  have hl : 0 < largeSlope d := by linarith
  exact ((saw_linear_interval hs (shiftPhase d i) a b).add (saw_linear_interval hd 0 a b)).sub
    (saw_linear_interval hl (shiftPhase d i) a b)

theorem labelOsc_bound (hm : 2 < M) (d : Pulse M) (i : ℕ) (a b : ℝ) :
    |∫ t in a..b, labelOsc d i t| ≤ pulseDeviation d := by
  obtain ⟨hs,hd⟩ := pulse_slopes hm d
  have hl : 0 < largeSlope d := by linarith
  have hs' := saw_linear_interval hs (shiftPhase d i) a b
  have hd' := saw_linear_interval hd 0 a b
  have hl' := saw_linear_interval hl (shiftPhase d i) a b
  unfold labelOsc pulseDeviation
  rw [intervalIntegral.integral_sub (hs'.add hd') hl', intervalIntegral.integral_add hs' hd']
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (saw_linear_bound hs (shiftPhase d i) a b) (saw_linear_bound hd 0 a b)))
      (saw_linear_bound hl (shiftPhase d i) a b))

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection

#print axioms labelOsc_eq
#print axioms labelOsc_interval
#print axioms labelOsc_bound
