import FieldPower
import FieldSlack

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

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}
open OpenRange VariableScan Real

theorem exact_value (ha : 2^60 ≤ a) :
    traceValue a (a-1) = Review.tolerance a + archSpare a +
      (∑ p ∈ costSet a, surplus a p) - 4/15 * log (Cost.singleProduct a) := by
  linarith only [split_value ha,reduced_eq ha]

theorem Near.value_lower (h : Near a) :
    Review.tolerance a ≤ traceValue a (a-1) + 4/15 * log (Cost.singleProduct a) :=
  h.floor.trans_eq (reduced_eq h.size)

theorem Near.power (h : Near a) (v : traceValue a (a-1) ≤ 0.023846) :
    PowerTest a := power_of_log (by linarith only [v,h.value_lower])

theorem Near.power_of_length (h : Near a) (hc : LengthComparison) : PowerTest a := by
  have ha := h.size
  apply h.power
  exact (value_of_length hc (by omega) (by omega) (.inr (by omega))).trans (by norm_num)

theorem Near.power_of_any (h : Near a) (hc : AnyGap a (a-1) 0.023846) : PowerTest a := by
  have ha := h.size
  exact h.power (value_of_any (by omega) (by omega) (.inr (by omega)) hc)

theorem Near.full_log (h : Near a) (v : traceValue a (a-1) ≤ 0.0514157) :
    weight a < 2^200 * Cost.singleProduct a ^ 53 := by
  by_contra! hp
  have hpos : (0:ℝ)<(Cost.singleProduct a:ℝ) := by exact_mod_cast product_pos a
  have hl := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^200 * (Cost.singleProduct a:ℝ)^53)
    (by exact_mod_cast hp : (2:ℝ)^200 * (Cost.singleProduct a:ℝ)^53 ≤ weight a)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hh := h.value_lower
  have ht := bitTolerance_200
  unfold bitTolerance Weighted93.slope Weighted93.rate at ht
  push_cast at ht
  unfold Review.tolerance Weighted93.slope Weighted93.rate at hh
  linarith only [hl,hh,ht,v,log_natCast_nonneg (Cost.singleProduct a)]

#check Near.power_of_length
#check Near.full_log

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms exact_value
#print axioms Near.value_lower
#print axioms Near.power
#print axioms Near.power_of_length
#print axioms Near.power_of_any
#print axioms Near.full_log
