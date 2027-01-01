import TailMajorant
import TailMass

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M]

theorem mass_product (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) :
    |tableB M (pulseTable d R) * (tableR M (pulseTable e R) - leading e)| ≤ Real.log R/R := by
  rw [← leading_eq hm hl e,abs_mul]
  exact (mul_le_mul (pulse_B_bound hm hl d hR) (pulse_mass_rate hm hl e hR) (abs_nonneg _)
    (Real.log_nonneg (by linarith))).trans_eq (by ring)

theorem two_residual (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) :
    twoPrime d e R - twoArithmetic d e =
      (tableB M (pulseTable d R) * (tableR M (pulseTable e R) - leading e) +
       tableB M (pulseTable e R) * (tableR M (pulseTable d R) - leading d))/2 +
      ((∫ v in Set.Ioi 1, centeredPair d e v) - ∫ v in Set.Ico 1 R, centeredPair d e v) := by
  rw [twoPrime,normalized,twoArithmetic,(kernel_cut hm hl d e hR).2]
  ring

/-- One cutoff works for all pairs of pulses, all real endpoints and all odd
prime moduli. This estimate concerns the arithmetic integral only. -/
theorem two_rate (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) :
    |twoPrime d e R - twoArithmetic d e| ≤ (4*Real.log R+6)/R := by
  rw [two_residual hm hl d e hR]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (abs_add_le _ _).trans
    (add_le_add (mass_product hm hl d e hR) (mass_product hm hl e d hR))
  refine (add_le_add (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
    ((pair_tail hm hl d e).2 R (by linarith))).trans_eq ?_
  ring

theorem two_converges (hm : M.Prime) (hl : 2 < M) (d e : Pulse M) :
    Tendsto (twoPrime d e) atTop (𝓝 (twoArithmetic d e)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (decay 4 6)
  filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
  rw [Real.norm_eq_abs]
  exact two_rate hm hl d e hR

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mass_product
#print axioms two_residual
#print axioms two_rate
#print axioms two_converges
