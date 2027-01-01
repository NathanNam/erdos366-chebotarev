import OcticCombined

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

structure Tier (k : ℕ) (r : Bool → ℝ) (d : ℝ) : Prop where
  low : 5 ≤ k
  cap : d ≤ 0.016
  pay : 8 * (0.10006125 + d) ≤ r true + r false
  numeric : ∀ b, (k:ℝ) * r b ≤ score 3.87 (hex.weightLog b) k ((k:ℝ)-1)

variable {k a b : ℕ} {d : ℝ} {r : Bool → ℝ} {p : Nat.Primes}

theorem weaken {m : ℕ} (h : Nat.Full k a) (hle : m ≤ k) : Nat.Full m a :=
  fun q hq => dvd_trans (pow_dvd_pow q hle) (h q hq)

theorem val_ge (h : Nat.Full k a) (hp : p.val ∣ a) (ha : a ≠ 0) :
    k ≤ a.factorization p.val :=
  (p.prop.pow_dvd_iff_le_factorization ha).mp (h p.val (Nat.mem_primeFactors.mpr ⟨p.prop,hp,ha⟩))

theorem Tier.low_rate (h : Tier k r d) (p : Nat.Primes)
    (hs : p.val ≤ 3 ∨ ¬p.val ∣ a) (ha : a ≠ 0) (hf : Nat.Full k a) :
    OcticScore.rate a p + d * a.factorization p.val ≤ OcticCombined.rate a b p := by
  rw [OcticCombined.rate,OcticBinary.rate]
  have h0 := OcticCombined.saved_nonneg (a.factorization 2)
  have h1 := OcticCombined.refund_nonneg a b
  by_cases hp : p.val ∣ a
  · have he : p.val = 2 ∨ p.val = 3 := by have := p.prop.two_le; omega
    have hm := val_ge hf hp ha
    have hm' := h.low.trans hm
    have hl := mul_le_mul_of_nonneg_right h.cap (Nat.cast_nonneg (α:=ℝ) (a.factorization p.val))
    rcases he with he|he
    · rw [he] at hm' hl ⊢
      have hh : (5:ℝ) ≤ a.factorization 2 := by exact_mod_cast hm'
      simp only [OcticBinary.saved,ite_true,ite_false,show (2:ℕ) ≠ 3 by decide,
        show a.factorization 2 ≠ 0 by omega,show a.factorization 2 ≠ 3 by omega,
        show a.factorization 2 ≠ 4 by omega,mul_one,mul_zero]
      split
      · rename_i e
        rw [e,Nat.cast_ofNat] at hl ⊢
        linarith only [hl]
      · linarith only [hl,hh]
    rw [he] at hm' hl ⊢
    have hh : (5:ℝ) ≤ a.factorization 3 := by exact_mod_cast hm'
    simp only [OcticScore.refund3,OcticScore.branchBonus,ite_true,ite_false,
      Bool.false_eq_true,show (3:ℕ) ≠ 2 by decide,show 3 ≤ a.factorization 3 by omega,
      show a.factorization 3 ≠ 3 by omega,show a.factorization 3 ≠ 4 by omega,mul_one,mul_zero]
    linarith
  rw [Nat.factorization_eq_zero_of_not_dvd hp,Nat.cast_zero,mul_zero]
  split_ifs <;> linarith

theorem Tier.ordinary {X : Qbar} {w : Fin 4 → Qbar}
    (ht : Tier k r d) (h : Factored X w) (hp : 3 < p.val) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (m : ℕ) (hm : k ≤ m)
    (hc : JExact (8*(σ X+ε b)) m ((m:ℝ)-1)) : OcticScore.Gains σ w (m*r b) := by
  have hi : (k:ℝ) ≤ m := by exact_mod_cast hm
  have hk : (5:ℝ) ≤ k := by exact_mod_cast ht.low
  obtain ⟨a,d,c1,d1,d2,d3,lo⟩ := Three366.benchmark (by linarith) hi
    le_rfl le_rfl (by linarith) (by linarith) (ht.numeric b)
  obtain ⟨f,fl,ft⟩ := Ordinary366.benchmark hp b (by linarith : (3:ℝ) ≤ m)
    hc (fun i => σ (w i)) (h.eq_flag σ b) (h.exact_flag σ b hc.val) c1 d1 d2 d3 lo
  exact ⟨f,fl,ft.ge⟩

end
end Paired366
open Paired366
#print axioms Paired366.weaken
#print axioms Paired366.val_ge
#print axioms Paired366.Tier.low_rate
#print axioms Paired366.Tier.ordinary
