import MixedProduct

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Weighted93 Finset

def excess (m : ℕ) := units m - 10*wt m
def rest (a : ℕ) := pack excess a

theorem mass_split {a : ℕ} (hf : Nat.Full 3 a) :
    mass a = weight a ^ 10 * rest a := by
  unfold mass weight rest pack
  rw [← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul,← pow_add]
  have high : 3 ≤ a.factorization p :=
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (Nat.mem_primeFactors.mp hp).2.2).mp (hf p hp)
  congr 1
  unfold excess units wt
  split_ifs <;> omega

theorem rest_pos (a : ℕ) : 0 < rest a := pack_pos _ _

theorem rest_val (a p : ℕ) : (rest a).factorization p = excess (a.factorization p) :=
  pack_val _ (by decide) a p

theorem extra_units (m : ℕ) (hm : 4 ≤ m) :
    4 ≤ excess m ∧ (6 ≤ m → 76 ≤ excess m) ∧
    (if m%3=1 then 5 else 0) + (if m%3=2 then 4 else 0) +
      (if 6 ≤ m then 9*m else 0) ≤ excess m := by
  unfold excess units wt
  split_ifs <;> omega

theorem rest_dvd {p : ℕ} (a : ℕ) (hp : Nat.Prime p) (j : ℕ)
    (hj : j ≤ excess (a.factorization p)) : p^j ∣ rest a := by
  rw [hp.pow_dvd_iff_le_factorization (rest_pos a).ne',rest_val]
  exact hj

theorem weight_pos (a : ℕ) : 0 < weight a := pack_pos wt a

end
end Mixed366
#print axioms Mixed366.mass_split
#print axioms Mixed366.rest_pos
#print axioms Mixed366.rest_val
#print axioms Mixed366.extra_units
#print axioms Mixed366.rest_dvd
#print axioms Mixed366.weight_pos
