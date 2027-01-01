import MixedPrice

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

theorem scores {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}
    (h : Factored X w) (h' : Factored (-X) v) (hx : X^2=(B:Qbar))
    (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs) :
    Scores w v 3.87 (tariff (B-1).natAbs B.natAbs) := by
  intro p σ
  let a := (B-1).natAbs
  by_cases hs : p.val ≤ 3
  · obtain ⟨f,hr,he⟩ := OcticCombined.scores h h' hx hb ha hf hg p σ
    exact ⟨f,hr,(mul_le_mul_of_nonneg_left (small _ _ _ hs) (by norm_num : (0:ℝ) ≤ 8)).trans he⟩
  by_cases hm : a.factorization p.val ≤ 4
  · obtain ⟨f,hr,he⟩ := OcticTail.scores h h' hx hb ha hf hg p σ
    exact ⟨f,hr,(mul_le_mul_of_nonneg_left (four _ _ _ (by omega) hm)
      (by norm_num : (0:ℝ) ≤ 8)).trans he⟩
  let g := fun q : Nat.Primes => if q=p then extra (a.factorization p.val) else 0
  have hp : Payable a g := by
    intro q
    by_cases hq : q=p
    · subst q
      right
      simpa only [g,ite_true] using orderHigh _ (Nat.lt_of_not_le hm)
    · left
      simp [g,hq]
  have gain := mixed_scores hp h h' hx hb ha hf hg p σ
  simpa only [g,a,ite_true,tariff,ite_eq_right (show p.val ≠ 2 by omega),
    ite_eq_right (show p.val ≠ 3 by omega),mul_zero,add_zero] using gain

theorem weighted {n : ℕ} (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    unitCost * (log (mass (n+1)) + (atTwo (n+1) : ℝ)*log 2 +
      (atThree (n+1) n : ℝ)*log 3) < 5.28323 := by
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
  unfold unitCost at a ⊢
  linarith only [a,u,OcticScore.sharper_cost]

end
end Mixed366
#print axioms Mixed366.scores
#print axioms Mixed366.weighted
