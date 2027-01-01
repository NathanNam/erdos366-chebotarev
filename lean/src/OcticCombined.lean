import OcticBinary
import OcticTernaryBound

/- The binary and ternary savings can be used simultaneously because their
   supports are disjoint. This gives one ceiling formula for all orders. -/
namespace OcticCombined
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OcticGlobal Real
open OcticBinary (saved)
open OcticScore (refund3)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def rate (a b : ℕ) (p : Nat.Primes) : ℝ :=
  OcticBinary.rate a p + refund3 a b * (if p.val=3 then 1 else 0)

theorem price (a b : ℕ) : HasPrimeSum (rate a b)
    (0.10006125*log a - log 2 - log 3 +
      saved (a.factorization 2)*log 2 + refund3 a b*log 3) :=
  (OcticBinary.price a).add (HasPrimeSum.three.const_mul _)

theorem scores {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}
    (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs) :
    Scores w v 3.87 (rate (B-1).natAbs B.natAbs) := by
  intro p σ
  unfold rate
  by_cases hp : p.val = 3
  · rw [ite_eq_left hp,mul_one,OcticBinary.rate,ite_eq_right (by omega : p.val≠2),
      mul_zero,add_zero]
    exact OcticScore.at_three h h' hx hb ha hf hg hp σ
  rw [ite_eq_right hp,mul_zero,add_zero]
  exact OcticBinary.scores h h' hx hb ha hf hg p σ

theorem log_upper {n : ℕ} (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (0.10006125-1/12) * log (↑(n+1:ℕ)) + saved ((n+1).factorization 2) * log 2 +
      refund3 (n+1) n * log 3 < 5.28323 := by
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have ea : (B-1).natAbs = n+1 := by unfold B; omega
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have a := OcticGlobal.assembled Consecutive366.comparison big
    (by norm_num : (1:ℝ)<3.87) (price (B-1).natAbs B.natAbs)
    (fun _ _ _ hx h h' => scores h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg))
  rw [ea,eb] at a
  have u := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  linarith only [a,u,OcticScore.sharper_cost]

lemma saved_nonneg (u : ℕ) : 0 ≤ saved u := by
  unfold saved
  split_ifs <;> first | norm_num; done | linarith [Nat.cast_nonneg (α:=ℝ) u]

lemma refund_nonneg (a b : ℕ) : 0 ≤ refund3 a b := by
  unfold refund3
  dsimp only
  generalize a.factorization 3 = m
  have t : (0:ℝ) ≤ m := by positivity
  simp only [OcticScore.branchBonus,Bool.false_eq_true,ite_true,ite_false]
  split_ifs <;> linarith

def bits (n : ℕ) : ℕ :=
  max 183 ⌈455.651 - 59.7803 * saved ((n+1).factorization 2)
    - 94.7495 * refund3 (n+1) n⌉₊

theorem bound {n : ℕ} (hn : 0 < n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    n+1 < 2^bits n := by
  by_contra! high
  have big : 2^182 ≤ n := by
    have u : 183 ≤ bits n := le_max_left _ _
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) u
    omega
  have pay := log_upper big hf hg
  have lo := log_le_log (by positivity : (0:ℝ)<2^bits n)
    (by exact_mod_cast high : (2:ℝ)^bits n ≤ ↑(n+1:ℕ))
  rw [log_pow] at lo
  have x : 455.651 - 59.7803 * saved ((n+1).factorization 2)
      - 94.7495 * refund3 (n+1) n ≤ (bits n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have c2 : 0.693147 ≤ log 2 := by beal_num
  have c3 : 1.098612 ≤ log 3 := by beal_num
  have e := saved_nonneg ((n+1).factorization 2)
  have t := refund_nonneg (n+1) n
  have h2 := mul_le_mul_of_nonneg_left c2 e
  have h3 := mul_le_mul_of_nonneg_left c3 t
  have h := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (bits n:ℝ))
  linarith only [pay,lo,x,e,t,h,h2,h3]

end
end OcticCombined
#print axioms OcticCombined.scores
#print axioms OcticCombined.log_upper
#print axioms OcticCombined.bound

