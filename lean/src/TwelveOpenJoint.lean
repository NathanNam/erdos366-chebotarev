import TwelveOpen
import CofSharp

/-! Select a comparison over the full unbounded tail. Each input may use
its own split between transfer cost and length deficit. -/

namespace Global366.SlotEnergy.Component.OpenRange
open Weighted93 Joint VariableScan
set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2400000

def Beyond (cut a : ℕ) : Prop := 0 < a ∧ Nat.Full 3 a ∧ cut < weight a

def ScanTo (cut : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → x^6*y^11*z^16 ≤ cut →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)

theorem beyond_of_scan {cut m : ℕ} (scan : ScanTo cut) (hm : 0 < m)
    (h2 : Nat.Full 2 m) (h3 : Nat.Full 3 (m+1)) : Beyond cut (m+1) := by
  refine ⟨Nat.succ_pos m,h3,?_⟩
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  rw [hw]
  by_contra! hle
  have hh := scan x y z hx hy hz hs (by omega) hle
  rw [← he,Nat.add_sub_cancel] at hh
  exact hh h2

theorem variable_certificate {cut : ℕ} (lower : 2^192 ≤ cut)
    (hc : ∀ a, Beyond cut a → ∃ ε τ : ℝ, Certificate a (a-1) ε τ ∧
      0.023835 + ε + τ < Review.tolerance a)
    (scan : ScanTo cut) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := beyond_of_scan scan hm h2 h3
  obtain ⟨ε,τ,hc',ht⟩ := hc (m+1) hd
  have ha := large_of_weight hd.1 hd.2.1 (lower.trans_lt hd.2.2)
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  exact ht.not_ge (certificate_bound ha.le h hc')

theorem full_certificate
    (hc : ∀ a, Beyond (2^200) a → Certificate a (a-1) 0.0000007 0.02758)
    (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  refine variable_certificate (cut:=2^200) (by decide) ?_ scan
  intro a ha
  refine ⟨_,_,hc a ha,?_⟩
  have hb := slack_lt (k:=200) ha.1 ha.2.2
  have hh : bitTolerance 200 ≤ slack 200 a := le_add_of_nonneg_right (le_max_left _ _)
  linarith only [hb,hh,bitTolerance_200]

theorem short_certificate
    (hc : ∀ a, Beyond (7*2^192/6) a → Certificate a (a-1) 0.000001 0.000010)
    (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  refine variable_certificate (cut:=7*2^192/6) (by decide) ?_ ?_
  · intro a ha
    refine ⟨_,_,hc a ha,short_margin ?_⟩
    have := ha.2.2
    omega
  · intro x y z hx hy hz hs ha hw
    exact scan x y z hx hy hz hs ha (by omega)

theorem recover_short (hc : LengthComparison) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  refine short_certificate ?_ scan
  intro a ha
  have hw := ha.2.2
  have h := large_of_weight ha.1 ha.2.1 (by omega)
  exact cert_of_length hc (by omega) (by omega) (.inr (by omega)) (by norm_num) (by norm_num)

theorem recover_full (hc : LengthComparison) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  refine full_certificate ?_ scan
  intro a ha
  have hw := ha.2.2
  have h := large_of_weight ha.1 ha.2.1 (by omega)
  exact cert_of_length hc (by omega) (by omega) (.inr (by omega)) (by norm_num) (by norm_num)

#check variable_certificate
#check short_certificate
#check full_certificate

end Global366.SlotEnergy.Component.OpenRange

open Global366.SlotEnergy.Component.OpenRange
#print axioms Beyond
#print axioms ScanTo
#print axioms beyond_of_scan
#print axioms variable_certificate
#print axioms full_certificate
#print axioms short_certificate
#print axioms recover_short
#print axioms recover_full
