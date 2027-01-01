import CofOnce

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open VariableScan

set_option exponentiation.threshold 2200

def ShortInputs (a : ℕ) : Prop :=
  Domain 192 a ∧ 7*2^192 < 6*Weighted93.weight a

theorem short_margin {a : ℕ} (h : 7*2^192 < 6*Weighted93.weight a) :
    0.023835 + 0.000001 + 0.000010 < Review.tolerance a := by
  unfold Review.tolerance Weighted93.slope Weighted93.rate
  linarith only [short_log h,Real.log_two_gt_d9,Spectral93.log_three.2]

theorem full_margin {a : ℕ} (h : Domain 200 a) :
    0.023835 + 0.0000007 + 0.02758 < Review.tolerance a := by
  have H := slack_lt (k:=200) (a:=a) (by have := h.2.2.2.1; omega) h.2.1
  have hh : bitTolerance 200 ≤ slack 200 a := le_add_of_nonneg_right (le_max_left _ _)
  linarith only [H,hh,bitTolerance_200]

theorem from_full (hc : ∀ a, Domain 200 a → Once a (a-1) 0.0000007 0.02758)
    (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := VariableScan.outside (k:=200) (by decide) scan hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  exact (not_le.mpr (full_margin hd)) (tolerance_le hd.2.2.2.1.le h (hc (m+1) hd))

theorem from_short (hc : ∀ a, ShortInputs a → Once a (a-1) 0.000001 0.000010)
    (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := VariableScan.outside (k:=192) le_rfl (short_base scan) hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  have hw' : 7*2^192 < 6*Weighted93.weight (m+1) := by
    by_contra! hle
    rw [hw] at hle
    have hh := scan x y z hx hy hz hs (by omega) hle
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  exact (not_le.mpr (short_margin hw')) (tolerance_le hd.2.2.2.1.le h (hc (m+1) ⟨hd,hw'⟩))

theorem recover (hc : LengthComparison) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_short (fun a hd => once_of_length hc (by have := hd.1.2.2.2.1; omega)
    (a-1) (by norm_num) (by norm_num)) scan

#check from_full
#check from_short
#check recover

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms ShortInputs
#print axioms short_margin
#print axioms full_margin
#print axioms from_full
#print axioms from_short
#print axioms recover
