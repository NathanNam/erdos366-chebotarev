import FieldBridge

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 2600
open OpenRange VariableScan Real
variable {a : ℕ}

/-- A pure integer target. The product counts only singly occurring predecessor primes above 3. -/
def PowerTest (a : ℕ) := weight a ^ 9 < 2^1730 * Cost.singleProduct a ^ 470

theorem product_pos (a : ℕ) : 0 < Cost.singleProduct a := prod_pos (fun p _ => Cost.single_pos a p)

theorem power_of_log (h : Review.tolerance a ≤ 0.023846 + 4/15*log (Cost.singleProduct a)) :
    PowerTest a := by
  unfold PowerTest
  by_contra! hx
  have hp : (0:ℝ)<(Cost.singleProduct a:ℝ) := by exact_mod_cast product_pos a
  have hl := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^1730 * (Cost.singleProduct a:ℝ)^470)
    (by exact_mod_cast hx : (2:ℝ)^1730 * (Cost.singleProduct a:ℝ)^470 ≤ (weight a:ℝ)^9)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  unfold Review.tolerance Weighted93.slope Weighted93.rate at h
  linarith only [hl,h,log_natCast_nonneg (Cost.singleProduct a),Real.log_two_gt_d9,Spectral93.log_three.2]

theorem power_of_size (ha : 0 < a) (hf : Nat.Full 3 a)
    (hp : a ≤ Cost.singleProduct a ^ 16) : PowerTest a := by
  have hu := (weight_power ha hf).trans (Nat.pow_le_pow_left hp 16)
  have hl : (weight a ^ 9)^5 ≤ (Cost.singleProduct a ^ 470)^5 := by
    rw [← pow_mul,mul_comm 9 5,pow_mul]
    have hw := Nat.pow_le_pow_left hu 9
    rw [← pow_mul (Cost.singleProduct a) 16 16,← pow_mul (Cost.singleProduct a) (16*16) 9] at hw
    rw [← pow_mul (Cost.singleProduct a) 470 5]
    exact hw.trans (Nat.pow_le_pow_right (product_pos a) (by decide : 16*16*9 ≤ 470*5))
  have h : weight a ^ 9 ≤ Cost.singleProduct a ^ 470 :=
    le_of_not_gt fun hh => hl.not_gt (Nat.pow_lt_pow_left hh (by decide : 5≠0))
  exact h.trans_lt (by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (show (1:ℕ)<2^1730 by decide) (pow_pos (product_pos a) 470))

theorem powerful_cut (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1)) (h : PowerTest a) :
    6 * weight a ≤ 7 * 2^192 := by
  unfold PowerTest at h
  rw [Cost.single_full ha hb,one_pow,mul_one] at h
  by_contra! hw
  have hu := Nat.pow_lt_pow_left hw (by decide : 9 ≠ 0)
  rw [mul_pow,mul_pow] at hu
  have hc : 6^9*2^1730 ≤ (7:ℕ)^9 * (2^192)^9 := by decide
  exact h.not_ge (Nat.lt_of_mul_lt_mul_left (hc.trans_lt hu)).le
#check power_of_log
#check power_of_size

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms PowerTest
#print axioms product_pos
#print axioms power_of_log
#print axioms power_of_size
#print axioms powerful_cut
