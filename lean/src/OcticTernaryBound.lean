import OcticTernary
import Consecutive

/- The original powerful n, cube-full n+1 orientation. -/
namespace OcticScore
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OcticGlobal Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option exponentiation.threshold 650

/-- Bit cutoff at m = v₃(n+1), k = v₃(n). -/
def ternaryBits (m k : ℕ) : ℕ :=
  if m=3 then 449 else if m=4 then 444 else
  if 5≤m then max 183 (441 - 3*(m-5)/2) else if 3≤k then 432 else 456

lemma sharper_cost :
    log 8/6 + 0.0001 + log 3/2 + max 0 (log 24 + budget 3.87) + log 2 + log 3 < 5.28323 := by
  unfold budget
  beal_num

lemma log_upper3 {n : ℕ} (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (0.10006125-1/12) * log (↑(n+1:ℕ)) + refund3 (n+1) n * log 3 < 5.28323 := by
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have ea : (B-1).natAbs = n+1 := by unfold B; omega
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have a := OcticGlobal.assembled Consecutive366.comparison big
    (by norm_num : (1:ℝ)<3.87) (price3 (B-1).natAbs B.natAbs)
    (fun _ _ _ hx h h' => scores3 h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg))
  rw [ea,eb] at a
  have u := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  linarith only [a,u,sharper_cost]

private lemma margin (a b : ℕ) :
    0 ≤ refund3 a b ∧ 5.28323 <
      (0.10006125-1/12) * (((ternaryBits (a.factorization 3) (b.factorization 3)):ℝ) * 0.693147) +
      refund3 a b * 1.098612 := by
  unfold refund3
  dsimp only
  generalize a.factorization 3 = m
  generalize b.factorization 3 = k
  by_cases h3 : m=3
  · subst m; norm_num [ternaryBits,branchBonus]
  by_cases h4 : m=4
  · subst m; norm_num [ternaryBits,branchBonus]
  by_cases h5 : 5≤m
  · have h : (5:ℝ) ≤ m := by exact_mod_cast h5
    have r : 882 ≤ 2*(ternaryBits m k:ℝ)+3*((m:ℝ)-5) := by
      have u : 897 ≤ 2*ternaryBits m k + 3*m := by
        simp only [ternaryBits,ite_eq_right h3,ite_eq_right h4,ite_eq_left h5]
        omega
      linarith only [show (897:ℝ) ≤ 2*(ternaryBits m k:ℝ)+3*m by exact_mod_cast u]
    simp only [ite_eq_left (show 3≤m by omega),branchBonus,ite_eq_right h3,ite_eq_right h4,
      Bool.false_eq_true,ite_true,ite_false]
    constructor <;> linarith only [r,h]
  have u : ¬3≤m := by omega
  by_cases hk : 3≤k <;> norm_num [ternaryBits,h3,h4,h5,u,hk]

theorem ternary_bound {n : ℕ} (hn : 0 < n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    n+1 < 2^ternaryBits ((n+1).factorization 3) (n.factorization 3) := by
  let r := ternaryBits ((n+1).factorization 3) (n.factorization 3)
  by_contra! high
  have big : 2^182 ≤ n := by
    have u : 183 ≤ r := by unfold r ternaryBits; split_ifs <;> omega
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) u
    change 2^r ≤ n+1 at high
    omega
  have cap := log_upper3 big hf hg
  obtain ⟨nn,cost⟩ := margin (n+1) n
  have lo := log_le_log (by positivity : (0:ℝ)<2^r)
    (by exact_mod_cast high : (2:ℝ)^r ≤ ↑(n+1:ℕ))
  rw [log_pow] at lo
  have l2 := mul_le_mul_of_nonneg_left (by beal_num : (0.693147:ℝ) ≤ log 2)
    (by positivity : 0 ≤ (r:ℝ))
  have l3 := mul_le_mul_of_nonneg_left (by beal_num : (1.098612:ℝ) ≤ log 3) nn
  linarith only [cap,lo,cost,l2,l3]

end
end OcticScore
#print axioms OcticScore.log_upper3
#print axioms OcticScore.ternary_bound

