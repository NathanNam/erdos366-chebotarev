import AbelSmall

namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Splice.Cross.Tail.Reflection.Progression
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 2200
open VariableScan

theorem conditional_ceiling (hc : LengthComparison) {a b : ℕ} (ha : 36 ≤ a)
    (h : Neighbours a b) : Profile366.excess a b ≤ 3/2 * 0.023835 := by
  by_contra! hlt
  let δ := (0.023835 + 2/3 * Profile366.excess a b)/2
  have hd : 0.023835 < δ := by unfold δ; linarith
  have hb := degree_upper ha h (length_iff.mp hc) (degree_cover_eps _ hd)
  unfold δ at hb
  linarith

/-- A simple rational cutoff with 7^9 > 4 * 6^9. -/
def ShortScan : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → 6*(x^6*y^11*z^16) ≤ 7*2^192 →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)

theorem short_of_full (h : Predecessors200) : ShortScan := by
  intro x y z hx hy hz hs ha hw
  exact h x y z hx hy hz hs ha (by omega)

theorem short_base (h : ShortScan) : CheckedTo 192 := by
  intro x y z hx hy hz hs ha hw
  exact h x y z hx hy hz hs ha (by omega)

theorem short_log {w : ℕ} (hw : 7*2^192 < 6*w) :
    1730*Real.log 2 < 9*Real.log (w:ℝ) := by
  have h : 2^1730 < w^9 := by
    have hu := Nat.pow_lt_pow_left hw (by decide : 9 ≠ 0)
    rw [mul_pow,mul_pow] at hu
    have hc : 6^9*2^1730 ≤ (7:ℕ)^9 * (2^192)^9 := by decide
    exact Nat.lt_of_mul_lt_mul_left (hc.trans_lt hu)
  have hlog := Real.log_lt_log (by positivity : (0:ℝ) < (2:ℝ)^1730)
    (by exact_mod_cast h : (2:ℝ)^1730 < (w:ℝ)^9)
  rw [Real.log_pow,Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

theorem short_tolerance {a : ℕ} (h : 7*2^192 < 6*Weighted93.weight a) :
    0.023835 < Review.tolerance a := by
  unfold Review.tolerance Weighted93.slope Weighted93.rate
  linarith only [short_log h,Real.log_two_gt_d9,Spectral93.log_three.2]

theorem from_short_scan (hc : LengthComparison) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have ha := (VariableScan.outside (k:=192) le_rfl (short_base scan) hm h2 h3).2.2.2.1
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  have hw' : 7*2^192 < 6*Weighted93.weight (m+1) := by
    by_contra! hle
    rw [hw] at hle
    have hh := scan x y z hx hy hz hs (by omega) hle
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  linarith only [conditional_ceiling hc (by omega) h,sharp_floor ha.le h,short_tolerance hw']

#check conditional_ceiling
#check from_short_scan

end
end Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component
#print axioms conditional_ceiling
#print axioms ShortScan
#print axioms short_of_full
#print axioms short_base
#print axioms short_log
#print axioms short_tolerance
#print axioms from_short_scan
