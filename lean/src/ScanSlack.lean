import MarkReduction
import GapSupport

/-! Testing the scan-dependent allowance proposed in the five-leaf review.
The scan, packet construction, and length comparison remain hypotheses. -/
namespace Global366.SlotEnergy.VariableScan
open Real Weighted93 Profile366 Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1100

def CheckedTo (k : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → x^6*y^11*z^16 ≤ 2^k →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)

def Extra (k : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → 2^200 < x^6*y^11*z^16 → x^6*y^11*z^16 ≤ 2^k →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)

theorem original : CheckedTo 200 ↔ Predecessors200 := Iff.rfl

theorem extend {k : ℕ} (base : Predecessors200) (more : Extra k) : CheckedTo k := by
  intro x y z hx hy hz hs ha hw
  rcases le_or_gt (x^6*y^11*z^16) (2^200) with h|h
  · exact base x y z hx hy hz hs ha h
  · exact more x y z hx hy hz hs ha h hw

def Domain (k a : ℕ) : Prop :=
  Nat.Full 3 a ∧ 2^k < weight a ∧ 2^(5*k) < a^16 ∧ 2^60 < a ∧ a < 2^456

theorem outside {k m : ℕ} (hk : 192 ≤ k) (scan : CheckedTo k)
    (hm : 0 < m) (h2 : Nat.Full 2 m) (h3 : Nat.Full 3 (m+1)) : Domain k (m+1) := by
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  have hb : 2^k < weight (m+1) := by
    by_contra! h
    rw [hw] at h
    have hh := scan x y z hx hy hz hs (by omega) h
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  have hid : weight (m+1)^5 * (x^2*y)^9 = (m+1)^16 := by rw [hw,he]; ring
  have hpow : 2^(5*k) < (m+1)^16 := by
    rw [mul_comm 5 k,pow_mul,← hid]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left hb (by decide : 5 ≠ 0))
      (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨h3,hb,hpow,?_,Consecutive366.original_bound hm h2 h3⟩
  by_contra! hsmall
  apply hpow.not_ge
  apply (Nat.pow_le_pow_left hsmall 16).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A real-valued centre avoids integer rounding at odd exponents. -/
def slack (k a : ℕ) : ℝ :=
  bitTolerance k + max 0 (0.0102 * (log a - k*log 2/2))

/-- The exact weight strictly beats this budget, even at the baseline itself. -/
theorem slack_lt {k a : ℕ} (ha : 0<a) (hw : 2^k < weight a) :
    slack k a < Review.tolerance a := by
  have h1 := Real.log_lt_log (by positivity : (0:ℝ)<(2:ℝ)^k)
    (by exact_mod_cast hw : (2:ℝ)^k < weight a)
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<(a:ℝ)^2)
    (by exact_mod_cast square_le_weight ha : (a:ℝ)^2 ≤ weight a)
  rw [log_pow] at h1
  rw [log_pow,Nat.cast_ofNat] at h2
  unfold slack bitTolerance Review.tolerance Weighted93.slope Weighted93.rate
  rcases le_or_gt (0.0102 * (log a - k*log 2/2)) 0 with h|h
  · rw [max_eq_left h]
    linarith only [h1]
  · rw [max_eq_right h.le]
    linarith only [h,h2]

theorem sharp_floor {a b : ℕ} (ha : 2^60 ≤ a) (h : Neighbours a b) :
    3/2 * Review.tolerance a ≤ Profile366.excess a b := by
  unfold Review.tolerance
  linarith only [excess_weight_floor ha h]

theorem budgets :
    degreeBudget (bitTolerance 207) 2 < 0.064312 ∧
    0.0678555 < degreeBudget (bitTolerance 208) 2 ∧
    degreeBudget (bitTolerance 208) 2 < 0.067856 ∧
    bitTolerance 208 < 0.079774 := by
  unfold degreeBudget bitTolerance Weighted93.slope Weighted93.rate
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9,Spectral93.log_three.1,Spectral93.log_three.2]

/-- Packets may be chosen using the exact logarithmic weight of each input. -/
theorem pointwise {k : ℕ} (hk : 192 ≤ k) (scan : CheckedTo k)
    (hc : ∀ a : ℕ, Domain k a → OctetLength (-(a:ℤ)))
    (hp : ∀ a : ℕ, Domain k a → ∃ δ : ℝ, δ < Review.tolerance a ∧
      OctetPackets (-(a:ℤ)) δ) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := outside hk scan hm h2 h3
  have ha := hd.2.2.2.1
  obtain ⟨δ,hδ,hp'⟩ := hp _ hd
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have ho : orient (m+1) m = -((m+1:ℕ):ℤ) := by simp [orient]
  have hhi := octet_upper (δ:=δ) (by omega) h
    (by rw [ho]; omega) (by rw [ho]; exact hc _ hd) (by rw [ho]; exact hp')
  linarith only [sharp_floor ha.le h,hhi,hδ]

theorem octet {k : ℕ} (hk : 192 ≤ k) (scan : CheckedTo k)
    (hc : ∀ a : ℕ, Domain k a → OctetLength (-(a:ℤ)))
    (hp : ∀ a : ℕ, Domain k a → OctetPackets (-(a:ℤ)) (slack k a)) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  apply pointwise hk scan hc
  intro a ha
  exact ⟨_,slack_lt (by have := ha.2.2.2.1; omega) ha.2.1,hp a ha⟩

theorem direct {k : ℕ} (hk : 192 ≤ k) (scan : CheckedTo k) {δ : ℝ}
    (hδ : 0 ≤ δ) (hle : δ ≤ bitTolerance k) (hcomp : ImaginaryStableSlack δ) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := outside hk scan hm h2 h3
  have ha := hd.2.2.2.1
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have hhi := direct_upper (by omega) h hδ hcomp
  have hlt := slack_lt (Nat.succ_pos m) hd.2.1
  have hl : bitTolerance k ≤ slack k (m+1) := le_add_of_nonneg_right (le_max_left ..)
  linarith only [sharp_floor ha.le h,hhi,hle,hlt,hl]
end
end Global366.SlotEnergy.VariableScan
open Global366.SlotEnergy.VariableScan
#print axioms Global366.SlotEnergy.VariableScan.extend
#print axioms outside
#print axioms slack_lt
#print axioms budgets
#check pointwise
#print axioms pointwise
#check Global366.SlotEnergy.VariableScan.octet
#print axioms Global366.SlotEnergy.VariableScan.octet
#check direct
#print axioms direct
