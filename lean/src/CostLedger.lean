import CostUpper
import CostLower
import CostOrbitHeight
import FinishJoint

/-! Isolate what the two small primes and the singly occurring
predecessor primes must supply. No global comparison is assumed. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
open Real
variable {Z u x y : E} {a m : ℕ} {T : Family E} {r₁ r₃ : ℝ}

set_option exponentiation.threshold 1000

def debit (a : ℕ) (p : Nat.Primes) : ℝ :=
  top * (a.factorization p.val:ℝ)*log p.val

def smallPart (a : ℕ) (x y : E) (T : Family E) :=
  (localBalance x y T ⟨2,Nat.prime_two⟩ - debit a ⟨2,Nat.prime_two⟩) +
  (localBalance x y T ⟨3,Nat.prime_three⟩ - debit a ⟨3,Nat.prime_three⟩)

def single (a : ℕ) (p : Nat.Primes) :=
  if 5 ≤ p.val ∧ (a-1).factorization p.val=1 then p.val else 1

def singleProduct (a : ℕ) := ∏ p ∈ arithSet a, single a p

theorem single_pos (a : ℕ) (p : Nat.Primes) : 0 < single a p := by
  unfold single
  split
  · exact p.prop.pos
  · exact Nat.zero_lt_one

theorem single_log (a : ℕ) : log (singleProduct a) = ∑ p ∈ arithSet a, log (single a p) := by
  rw [singleProduct,Nat.cast_prod,Real.log_prod]
  exact fun p _ => Nat.cast_ne_zero.mpr (single_pos a p).ne'

theorem single_full (ha : 2^60 ≤ a) (h : Nat.Full 2 (a-1)) : singleProduct a = 1 := by
  refine prod_eq_one fun p _ => ?_
  have h' := Profile366.gap (by omega : 0<a-1) h p.val p.prop
  unfold single
  rw [ite_eq_right (by omega)]

theorem debit_sum (ha : 0<a) : ∑ p ∈ arithSet a, debit a p = top * log a := by
  have he := Weighted93.log_sum ha (S:=primes a (a-1))
    (fun p h => by simp [primes,h]) (fun _ h => prime_mem h)
  rw [← he,mul_sum]
  unfold arithSet debit
  simpa only [mul_assoc] using! Finset.sum_subtype_of_mem
    (fun p : ℕ => top * ((a.factorization p:ℝ)*log p)) (s:=primes a (a-1))
    (p:=Nat.Prime) (fun _ h => prime_mem h)

theorem cap_exponent (ha : 0<a) (hu : a < 2^456) (p : Nat.Primes) :
    a.factorization p.val ≤ 456 := by
  have h : 2^a.factorization p.val ≤ a := (Nat.pow_le_pow_left p.prop.two_le _).trans
    (Nat.le_of_dvd ha (Nat.ordProj_dvd a p.val))
  by_contra! he
  exact hu.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) he.le).trans h)

theorem interval_three (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hm : a.factorization p.val=3)
    (he : p.val ∉ sevenA) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : BoxFamily (arithSet a) (1-u) (Z-Z^2*u) T)
    (hg : gain (arithSet a) T = boxSum (arithSet a) (1-u) (Z-Z^2*u)) :
    0.03128425 * log p.val ≤ localBalance (1-u) (Z-Z^2*u) T p ∧
      localBalance (1-u) (Z-Z^2*u) T p ≤ 0.031284625 * log p.val := by
  have h0 : 0 < a := by omega
  have hd := (p.prop.dvd_iff_one_le_factorization h0.ne').mpr (by omega : 1≤a.factorization p.val)
  have hmem : p ∈ arithSet a := Finset.mem_subtype.mpr (by
    simp [primes,Nat.mem_primeFactors.mpr ⟨p.prop,hd,h0.ne'⟩])
  exact ⟨balance_order_three ha hp hm he hz hu hn (fun v => (ht p hmem v).1),
    three_upper ha hp hm hz hu hn (cost_free_max hn ht hg hmem)⟩

theorem ledger (ha : 0<a)
    (h : ∀ p ∈ arithSet a, 5 ≤ p.val →
      localBalance x y T p ≤ debit a p + (4/15)*log (single a p)) :
    (∑ p ∈ arithSet a, localBalance x y T p) ≤
      top*log a + smallPart a x y T + (4/15)*log (singleProduct a) := by
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let three : Nat.Primes := ⟨3,Nat.prime_three⟩
  let r := fun p => localBalance x y T p - debit a p
  have h2 : two ∈ arithSet a := Finset.mem_subtype.mpr (by simp [primes,two])
  have h3 : three ∈ arithSet a := Finset.mem_subtype.mpr (by simp [primes,three])
  have hi (p) (hp : p ∈ arithSet a) :
      localBalance x y T p ≤ debit a p + ((if p=two then r two else 0) +
        (if p=three then r three else 0)) + (4/15)*log (single a p) := by
    by_cases h' : p=two
    · subst p
      have hn : two ≠ three := fun h => (by decide : (2:ℕ) ≠ 3) (congrArg Subtype.val h)
      simp [hn,r,show single a two = 1 by simp [single,two]]
    by_cases h'' : p=three
    · subst p
      simp [h',r,show single a three = 1 by simp [single,three]]
    have h2' : p.val ≠ 2 := fun he => h' (Subtype.ext he)
    have h3' : p.val ≠ 3 := fun he => h'' (Subtype.ext he)
    have h4 : p.val ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ p.prop)
    have := p.prop.two_le
    simpa only [ite_eq_right h',ite_eq_right h'',add_zero] using h p hp (by omega)
  have hh := sum_le_sum hi
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,debit_sum ha,← mul_sum,← single_log] at hh
  simpa only [sum_ite_eq',ite_eq_left h2,ite_eq_left h3] using! hh

theorem minimum (ha : 2^125 < a^2) :
    1.7922 < baseLine a + 1.3485 - top*log a ∧
    (2^100 ≤ a → 2.0585 < baseLine a + 1.3485 - top*log a) := by
  have h1 := log_lt_log (by positivity : (0:ℝ)<2^125) (by exact_mod_cast ha : (2:ℝ)^125 < a^2)
  rw [log_pow,log_pow] at h1
  push_cast at h1
  unfold baseLine coef top tail200
  constructor
  · rcases le_total 0 (0.0102*(log a - 100*log 2)) with h|h
    · rw [max_eq_right h]; linarith only [h,h1,log_two_gt_d9]
    · rw [max_eq_left h]; linarith only [h1,log_two_gt_d9]
  intro h
  have hh := log_le_log (by positivity : (0:ℝ)<2^100) (by exact_mod_cast h : (2:ℝ)^100 ≤ a)
  rw [log_pow] at hh
  push_cast at hh
  rw [max_eq_right (by linarith only [hh] : 0 ≤ 0.0102 * (log a - 100 * log 2))]
  linarith only [hh,log_two_gt_d9]

end Cost
end
end Global366

#print axioms Global366.Cost.interval_three
#print axioms Global366.Cost.ledger
#print axioms Global366.Cost.minimum
