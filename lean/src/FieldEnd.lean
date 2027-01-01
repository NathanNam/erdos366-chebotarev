import FieldBill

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
open OpenRange VariableScan

/-- This is an arithmetic statement about all cube-full inputs on the small
product tail. No bound on a and no powerfulness hypothesis on a-1 occur. -/
def ArithmeticTail :=
  ∀ a : ℕ, Near a → 7*2^192 < 6*weight a → Cost.singleProduct a ^ 16 < a → PowerTest a

theorem from_arithmetic (hc : ArithmeticTail) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hw : 7*2^192 < 6*Weighted93.weight (m+1) := by
    obtain ⟨x,y,z,hx,hy,hz,hs,he,h⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
    by_contra! hb
    rw [h] at hb
    have hh := scan x y z hx hy hz hs (by omega) hb
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  have ha := large_of_weight (show 0 < m+1 by omega) h3 (by omega)
  have ht : Near (m+1) := near_of_full ha.le h3 h2
  have hh : PowerTest (m+1) := by
    rcases le_or_gt (m+1) (Cost.singleProduct (m+1) ^ 16) with he|he
    · exact power_of_size (by omega) h3 he
    · exact hc _ ht hw he
  exact hw.not_ge (powerful_cut ha.le h2 hh)

theorem arithmetic_of_length (hc : LengthComparison) : ArithmeticTail :=
  fun _ h _ _ => h.power_of_length hc

theorem short_any (hc : ∀ a, Near a → 7*2^192 < 6*weight a →
    Cost.singleProduct a ^ 16 < a → AnyGap a (a-1) 0.023846) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_arithmetic (fun a h hw hp => h.power_of_any (hc a h hw hp)) scan

theorem full_any (hc : ∀ a, Near a → 2^200 < weight a → AnyGap a (a-1) 0.0514157)
    (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := beyond_of_scan (cut:=2^200) scan hm h2 h3
  have ha := large_of_weight hd.1 h3 (lt_trans (by decide) hd.2.2)
  have h := near_of_full ha.le h3 h2
  have hv := value_of_any (by omega) (by omega) (Or.inr (by omega)) (hc _ h hd.2.2)
  have hw := h.full_log hv
  rw [Cost.single_full ha.le h2,one_pow,mul_one] at hw
  exact hw.not_ge hd.2.2.le

#check from_arithmetic
#check short_any
#check full_any

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms ArithmeticTail
#print axioms from_arithmetic
#print axioms arithmetic_of_length
#print axioms short_any
#print axioms full_any
