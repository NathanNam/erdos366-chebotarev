import PairedLocal

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

variable {k : ℕ} {d : ℝ} {r : Bool → ℝ} {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}

def rate (a : ℕ) (d : ℝ) (p : Nat.Primes) :=
  OcticScore.rate a p + d * a.factorization p.val

theorem price (a : ℕ) (d : ℝ) : HasPrimeSum (rate a d)
    (0.10006125 * log a - log 2 - log 3 + d * log a) :=
  (OcticScore.price a).add ((HasPrimeSum.factorization a).const_mul d)

theorem Tier.scores (ht : Tier k r d) (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full k (B-1).natAbs) :
    Scores w v 3.87 (rate (B-1).natAbs d) := by
  intro p σ
  have hn := Int.natAbs_ne_zero.mpr ha
  by_cases hs : p.val ≤ 3 ∨ ¬p.val ∣ (B-1).natAbs
  · obtain ⟨f,hl,he⟩ := OcticCombined.scores h h' hx hb ha hf
      (weaken hg ((by decide : 3 ≤ 5).trans ht.low)) p σ
    exact ⟨f,hl,(mul_le_mul_of_nonneg_left (ht.low_rate (b:=B.natAbs) p hs hn hg)
      (by norm_num : (0:ℝ) ≤ 8)).trans he⟩
  push Not at hs
  obtain ⟨hp,hdiv⟩ := hs
  have hm := val_ge hg hdiv hn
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
  simp only [Bool.false_eq_true,ite_false,ite_true,rate,OcticScore.rate,
    ite_eq_right hp2,ite_eq_right hp3,sub_zero]
  have hb' := mul_le_mul_of_nonneg_left ht.pay
    (Nat.cast_nonneg (α:=ℝ) ((B-1).natAbs.factorization p.val))
  cases f <;> simp only [Bool.not_true,Bool.not_false] at tt <;> linarith only [gt,tt,hb']

theorem Tier.weighted (ht : Tier k r d) {n : ℕ} (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full k (n+1)) :
    (0.10006125 + d - 1/12) * log (↑(n+1:ℕ)) < 5.28323 := by
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have ea : (B-1).natAbs = n+1 := by unfold B; omega
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have a := OcticGlobal.assembled Consecutive366.comparison big
    (by norm_num : (1:ℝ)<3.87) (price (B-1).natAbs d)
    (fun _ _ _ hx h h' => ht.scores h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg))
  rw [ea,eb] at a
  have u := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  linarith only [a,u,OcticScore.sharper_cost]

theorem Tier.ceiling (ht : Tier k r d) {n bits : ℕ} (hb : 183 ≤ bits)
    (hd : 0 ≤ d) (enough : 5.28323 ≤ (0.10006125+d-1/12)*bits*0.69314718)
    (hf : Nat.Full 2 n) (hg : Nat.Full k (n+1)) : n+1 < 2^bits := by
  by_contra! high
  have hn : 2^182 ≤ n := by
    have := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans high
    omega
  have lo := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^bits)
    (by exact_mod_cast high : (2:ℝ)^bits ≤ ↑(n+1:ℕ))
  rw [log_pow] at lo
  have hl := mul_le_mul_of_nonneg_left (show (0.69314718:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) bits)
  have ha := mul_le_mul_of_nonneg_left (hl.trans lo)
    (show 0 ≤ 0.10006125+d-1/12 by linarith)
  linarith only [ha,ht.weighted hn hf hg,enough]

end
end Paired366
open Paired366
#print axioms Paired366.price
#print axioms Paired366.Tier.scores
#print axioms Paired366.Tier.weighted
#print axioms Paired366.Tier.ceiling
