import PairedHeight

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

variable {k : ℕ} {d : ℝ} {r : Bool → ℝ} {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}


theorem small_saving {a b : ℕ} (p : Nat.Primes) (hp : p.val ≤ 3)
    (hm : 5 ≤ a.factorization p.val) (hd : d ≤ 0.016) :
    OcticScore.rate a p + d * a.factorization p.val ≤ OcticCombined.rate a b p := by
  rw [OcticCombined.rate,OcticBinary.rate]
  have hh : (5:ℝ) ≤ a.factorization p.val := by exact_mod_cast hm
  have hl := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (a.factorization p.val))
  rcases (show p.val = 2 ∨ p.val = 3 by have := p.prop.two_le; omega) with he|he
  · rw [he] at hm hh hl ⊢
    simp only [OcticBinary.saved,ite_true,ite_false,show (2:ℕ) ≠ 3 by decide,
      show a.factorization 2 ≠ 0 by omega,show a.factorization 2 ≠ 3 by omega,
      show a.factorization 2 ≠ 4 by omega,mul_one,mul_zero]
    split
    · rename_i e
      rw [e,Nat.cast_ofNat] at hl ⊢
      linarith only [hl]
    · linarith only [hl,hh]
  rw [he] at hm hh hl ⊢
  simp only [OcticScore.refund3,OcticScore.branchBonus,ite_true,ite_false,
    Bool.false_eq_true,show (3:ℕ) ≠ 2 by decide,show 3 ≤ a.factorization 3 by omega,
    show a.factorization 3 ≠ 3 by omega,show a.factorization 3 ≠ 4 by omega,mul_one,mul_zero]
  linarith only [hl,hh]

def Payable (a : ℕ) (g : Nat.Primes → ℝ) :=
  ∀ p, g p ≤ 0 ∨ ∃ k r d, Tier k r d ∧ k ≤ a.factorization p.val ∧ g p ≤ d * a.factorization p.val

theorem mixed_scores {g : Nat.Primes → ℝ} (hg : Payable (B-1).natAbs g)
    (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (ht3 : Nat.Full 3 (B-1).natAbs) :
    Scores w v 3.87 (fun p => OcticScore.rate (B-1).natAbs p + g p) := by
  intro p σ
  have old := OcticCombined.scores h h' hx hb ha hf ht3 p σ
  have lift (hl : OcticScore.rate (B-1).natAbs p + g p ≤ OcticCombined.rate (B-1).natAbs B.natAbs p) :=
    let ⟨f,hi,he⟩ := old
    show ∃ f : Bool × Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (pair w v i)) (f i)) ∧
      8*(OcticScore.rate (B-1).natAbs p + g p) ≤ ∑ i,f i from
      ⟨f,hi,(mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8)).trans he⟩
  rcases hg p with hzero|⟨k,r,d,ht,hm,hprice⟩
  · apply lift
    rw [OcticCombined.rate,OcticBinary.rate]
    have h0 := OcticCombined.saved_nonneg ((B-1).natAbs.factorization 2)
    have h1 := OcticCombined.refund_nonneg (B-1).natAbs B.natAbs
    split_ifs <;> linarith
  by_cases hs : p.val ≤ 3
  · exact lift ((add_le_add le_rfl hprice).trans (small_saving p hs (ht.low.trans hm) ht.cap))
  have hp : 3 < p.val := by omega
  have high : (5:ℝ) ≤ (B-1).natAbs.factorization p.val := by exact_mod_cast ht.low.trans hm
  obtain ⟨f,hc⟩ := OcticInput.select (by linarith) (OcticInput.prod (map_sq σ hx) ha)
  have hp2 : p.val ≠ 2 := by omega
  have hp3 : p.val ≠ 3 := by omega
  simp only [shift,ite_eq_right hp2,mul_zero,add_zero] at hc
  obtain ⟨g,ag,gt⟩ := ht.ordinary h hp σ f _ hm hc
  obtain ⟨t,at',tt⟩ := ht.ordinary h' hp σ (!f) _ hm
    (by rw [map_neg,negflag];exact hc.neg)
  refine ⟨fun i => if i.1 then g i.2 else t i.2,?_,?_⟩
  · rintro ⟨b,i⟩
    cases b
    · exact at' i
    · exact ag i
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,OcticScore.rate,
    ite_eq_right hp2,ite_eq_right hp3,sub_zero]
  have hb' := mul_le_mul_of_nonneg_left ht.pay
    (Nat.cast_nonneg (α:=ℝ) ((B-1).natAbs.factorization p.val))
  cases f <;> simp only [Bool.not_true,Bool.not_false] at tt <;> linarith only [gt,tt,hb',hprice]

end
end Paired366
open Paired366
#print axioms Paired366.small_saving
#print axioms Paired366.Payable
#print axioms Paired366.mixed_scores
