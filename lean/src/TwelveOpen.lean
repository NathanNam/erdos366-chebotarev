import Erdos366Limits

/-! The comparison alone bounds the weight for either order of the
neighbours. The predecessor scan is used only after this estimate. -/

namespace Global366.SlotEnergy.Component.OpenRange
open Weighted93
set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2400000

theorem weight_power {a : ℕ} (ha : 0 < a) (hf : Nat.Full 3 a) :
    weight a ^ 5 ≤ a ^ 16 := by
  obtain ⟨x,y,z,hx,hy,_,_,he,hw⟩ := cube_full_factors ha hf
  have hid : weight a ^ 5 * (x^2*y)^9 = a^16 := by rw [hw,he]; ring
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (x^2*y)^9)).trans_eq hid

theorem large_of_weight {a : ℕ} (ha : 0 < a) (hf : Nat.Full 3 a)
    (hw : 2^192 < weight a) : 2^60 < a := by
  have hp : (2^60 : ℕ)^16 < a^16 := by
    rw [← pow_mul, show 60*16 = 192*5 by decide,pow_mul]
    exact (Nat.pow_lt_pow_left hw (by decide : 5 ≠ 0)).trans_le (weight_power ha hf)
  exact lt_of_not_ge fun h => hp.not_ge (Nat.pow_le_pow_left h _)

/-- Neither the search nor a prior upper bound is needed here. -/
theorem weight_ceiling (hc : LengthComparison) {a b : ℕ} (h : Neighbours a b) :
    6 * weight a ≤ 7 * 2^192 := by
  by_contra! hw
  have ha := large_of_weight h.1 h.2.2.1 (by omega)
  linarith only [conditional_ceiling hc (by omega) h,
    VariableScan.sharp_floor ha.le h,short_tolerance hw]

/-- Integer size ceiling obtained directly from the weight bound. -/
theorem size_ceiling (hc : LengthComparison) {a b : ℕ} (h : Neighbours a b) :
    a ≤ 85576196211044152472428119502 := by
  have hw := weight_ceiling hc h
  have hs := Profile366.square_le_weight h.1
  by_contra! hlarge
  have hp := Nat.pow_le_pow_left (show 85576196211044152472428119503 ≤ a by omega) 2
  have hn : 7 * 2^192 < 6 * (85576196211044152472428119503:ℕ)^2 := by decide
  omega

theorem short (hc : LengthComparison) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have hb := weight_ceiling hc h
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  rw [hw] at hb
  have hh := scan x y z hx hy hz hs (by omega) hb
  rw [← he,Nat.add_sub_cancel] at hh
  exact hh h2

theorem full (hc : LengthComparison) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  short hc (short_of_full scan)

theorem short_positive (hc : PositiveComparison) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  short (length_of_positive hc) scan

theorem full_positive (hc : PositiveComparison) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  full (length_of_positive hc) scan

end Global366.SlotEnergy.Component.OpenRange

namespace Erdos366Paper
open Global366.SlotEnergy.Component.OpenRange

theorem theorem_1_4_short_open (hD : HypothesisD) (hB : HypothesisBShort) : NoSolution :=
  short hD hB

theorem theorem_1_4_open (hD : HypothesisD) (hB : HypothesisB) : NoSolution :=
  full hD hB

theorem theorem_1_4_positive_short_open (hD : HypothesisDPositive)
    (hB : HypothesisBShort) : NoSolution := short_positive hD hB

theorem theorem_1_4_positive_open (hD : HypothesisDPositive) (hB : HypothesisB) :
    NoSolution := full_positive hD hB

end Erdos366Paper

open Global366.SlotEnergy.Component.OpenRange
#print axioms weight_power
#print axioms large_of_weight
#print axioms weight_ceiling
#print axioms size_ceiling
#print axioms short
#print axioms full
#print axioms short_positive
#print axioms full_positive
#print axioms Erdos366Paper.theorem_1_4_short_open
#print axioms Erdos366Paper.theorem_1_4_open
#print axioms Erdos366Paper.theorem_1_4_positive_short_open
#print axioms Erdos366Paper.theorem_1_4_positive_open
