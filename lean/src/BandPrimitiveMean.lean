import BandPrimitiveLabel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Reflection
variable {M : ℕ}

def meanOsc (d : Pulse M) (t : ℝ) :=
  (∑ i ∈ Ico 1 M, labelOsc d i t) / ((M:ℝ)-1)

theorem meanOsc_eq (hm : 2 < M) (d : Pulse M) {t : ℝ} (ht : 1 ≤ t) :
    meanOsc d t = avg M (tableSample (fullPulse d) t) - 1/2 := by
  have hM : 1 ≤ M := by omega
  have hm' : (M:ℝ)-1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 1 < M))).ne'
  unfold meanOsc avg
  simp only [fun i => labelOsc_eq d i ht, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hM, Nat.cast_one]
  field_simp

theorem meanOsc_interval (hm : 2 < M) (d : Pulse M) (a b : ℝ) :
    IntervalIntegrable (meanOsc d) volume a b := by
  have hi := IntervalIntegrable.sum (Ico 1 M) (f := labelOsc d)
    (fun i _ => labelOsc_interval hm d i a b)
  unfold meanOsc
  simpa only [Finset.sum_apply] using
    (hi.div_const ((M:ℝ)-1))

theorem meanOsc_bound (hm : 2 < M) (d : Pulse M) (a b : ℝ) :
    |∫ t in a..b, meanOsc d t| ≤ pulseDeviation d := by
  have hM : 1 ≤ M := by omega
  have hm' : 0 < (M:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < M))
  have hi (i : ℕ) (_ : i ∈ Ico 1 M) := labelOsc_interval hm d i a b
  unfold meanOsc
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum hi, abs_div,
    abs_of_pos hm', div_le_iff₀ hm']
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (s:=Ico 1 M) (fun i _ => labelOsc_bound hm d i a b)).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one, mul_comm]

theorem pulse_interval (hm : 2 < M) (d : Pulse M) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => avg M (tableSample (fullPulse d) t) - 1/2) volume a b := by
  refine (meanOsc_interval hm d a b).congr ?_
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  exact meanOsc_eq hm d (ha.trans ht.1.le)

theorem pulse_primitive_exact (hm : 2 < M) (d : Pulse M) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    |∫ t in a..b, (avg M (tableSample (fullPulse d) t) - 1/2)| ≤ pulseDeviation d := by
  have he : (∫ t in a..b, (avg M (tableSample (fullPulse d) t) - 1/2)) = ∫ t in a..b, meanOsc d t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (meanOsc_eq hm d (ha.trans ht.1)).symm
  rw [he]
  exact meanOsc_bound hm d a b

theorem pulse_primitive (hm : 2 < M) (d : Pulse M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |∫ t in a..b, (avg M (tableSample (fullPulse d) t) - 1/2)| ≤ C :=
  ⟨pulseDeviation d,pulseDeviation_nonneg hm d,pulse_primitive_exact hm d⟩

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection

#print axioms meanOsc_eq
#print axioms pulse_interval
#print axioms pulse_primitive_exact
#print axioms pulse_primitive
