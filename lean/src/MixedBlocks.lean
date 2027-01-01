import MixedResidual

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Finset

def block (a j : ℕ) := pack (fun m => if m=j then 1 else 0) a
def deep (a : ℕ) := pack (fun m => if 6 ≤ m then m else 0) a

theorem block_pos (a j : ℕ) : 0 < block a j := pack_pos _ _
theorem deep_pos (a : ℕ) : 0 < deep a := pack_pos _ _

theorem block_value (a j p : ℕ) (hj : j ≠ 0) :
    (block a j).factorization p = if a.factorization p = j then 1 else 0 :=
  pack_val (fun m => if m=j then 1 else 0) (by simp [Ne.symm hj]) a p

theorem block_squarefree (a j : ℕ) (hj : j ≠ 0) : Squarefree (block a j) := by
  apply Nat.squarefree_of_factorization_le_one (block_pos _ _).ne'
  intro p
  rw [block_value _ _ _ hj]
  split <;> omega

theorem blocks {a : ℕ} (ha : 0<a) (hf : Nat.Full 3 a) :
    a = block a 3^3 * block a 4^4 * block a 5^5 * deep a := by
  unfold block deep pack
  rw [← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_eq_self93 ha.ne').symm.trans (prod_congr rfl ?_)
  intro p hp
  have hm := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization ha.ne').mp (hf p hp)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 1
  dsimp only
  split_ifs <;> omega

theorem block_monomial (a : ℕ) :
    block a 3^60 * block a 4^115 * block a 5^164 * deep a^35 ≤ mass a := by
  unfold block deep mass pack
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
  unfold units
  dsimp only
  split_ifs <;> omega

theorem deep_residue (a : ℕ) :
    block a 4^5 * block a 5^4 * deep a^9 ≤ rest a := by
  unfold block deep rest pack
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
  dsimp only
  by_cases h : 4 ≤ a.factorization p
  · have := (extra_units _ h).2.2
    split_ifs at * <;> omega
  · split_ifs <;> omega

end
end Mixed366
#print axioms Mixed366.block_pos
#print axioms Mixed366.deep_pos
#print axioms Mixed366.block_value
#print axioms Mixed366.block_squarefree
#print axioms Mixed366.blocks
#print axioms Mixed366.block_monomial
#print axioms Mixed366.deep_residue
