import TwelveJoint

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.Twelve OpenRange Real VariableScan

variable {a : ℕ}
theorem tolerance_upper (h : Beyond (2^200) a) :
    Review.tolerance a < 0.051416 + 0.016365 * (log a - 62.5 * log 2) := by
  have hw := weight_power h.1 h.2.1
  have hw' : 0 < weight a := lt_trans (by decide) h.2.2
  have hl := log_le_log (by positivity : (0:ℝ)<(weight a:ℝ)^5)
    (by exact_mod_cast hw : (weight a:ℝ)^5 ≤ (a:ℝ)^16)
  rw [log_pow,log_pow] at hl
  have hs := log_size (beyond_square h).le
  norm_num only [Nat.cast_ofNat] at hl hs
  unfold Review.tolerance Weighted93.slope Weighted93.rate
  linarith only [hl,hs,Real.log_two_lt_d9,Real.log_two_gt_d9,Spectral93.log_three.1]

/-- This measures the loss of a particular upper bound, not a lower bound on the gain. -/
theorem direct_loss (h : Beyond (2^200) a) (hb : Nat.Full 2 (a-1)) :
    Review.tolerance a + 2.2506 + 0.004307 * (log a - 62.5*log 2) +
      0.00905375 * log (supported (arithSet a) a) < majorant a := by
  have ha := large_of_weight h.1 h.2.1 (lt_trans (by decide) h.2.2)
  rw [majorant,Cost.single_full ha.le hb,Nat.cast_one,log_one]
  linarith only [tolerance_upper h,Real.log_two_gt_d9]

theorem powerful_loss (h : Beyond (2^200) a) (hb : Nat.Full 2 (a-1)) :
    Review.tolerance a + 2.2506 < majorant a := by
  have hs := log_size (beyond_square h).le
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [direct_loss h hb,hs,Real.log_natCast_nonneg (supported (arithSet a) a)]
#check direct_loss

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms tolerance_upper
#print axioms direct_loss
#print axioms powerful_loss
