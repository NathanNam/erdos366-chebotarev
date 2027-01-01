import MixedTop

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Weighted93 Finset
variable {n : ℕ}

theorem mixed_limit (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    block (n+1) 3^60 * block (n+1) 4^115 * block (n+1) 5^164 *
      deep (n+1)^35 * tax (n+1) n < 5*2^9111 :=
  (Nat.mul_le_mul_right _ (block_monomial (n+1))).trans_lt (ceiling hf hg)

theorem top_cube (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^911 ≤ weight (n+1)) :
    ∃ x : ℕ, n+1=x^3 ∧ Squarefree x ∧ Nat.Coprime x 6 := by
  have low := high_cut hf hg hi (r:=10) (by decide)
  have hr : rest (n+1) < 10 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (tax_pos _ _)) low
  have small := removeSmall (Nat.succ_pos n) hg
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (rest_pos _))
      (low.trans (by decide : 10 < 10240)))
  have h : ∀ p ∈ (n+1).primeFactors, (n+1).factorization p=3 := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have hm := (pr.pow_dvd_iff_le_factorization (show n+1 ≠ 0 by omega)).mp (hg p hp)
    by_contra! hu
    have lo := (extra_units _ (by omega : 4 ≤ (n+1).factorization p)).1
    have div := rest_dvd _ pr 4 lo
    exact hr.not_ge (((by decide : 10 ≤ (2:ℕ)^4).trans
      (Nat.pow_le_pow_left pr.two_le _)).trans (Nat.le_of_dvd (rest_pos _) div))
  have hk : n+1=block (n+1) 3^3 := by
    unfold block pack
    rw [← prod_pow]
    refine (Nat.prod_primeFactors_pow_eq_self93 (Nat.succ_ne_zero n)).symm.trans (prod_congr rfl ?_)
    intro p hp
    simp [h p hp]
  have d : block (n+1) 3 ∣ n+1 := dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) (dvd_of_eq hk.symm)
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ block (n+1) 3 from fun u => small.1 (u.trans d))
  have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ block (n+1) 3 from fun u => small.2.1 (u.trans d))
  exact ⟨_,hk,block_squarefree _ _ (by decide),(c2.mul_left c3).symm⟩

end
end Mixed366
#print axioms Mixed366.mixed_limit
#print axioms Mixed366.top_cube
