import MixedProduct
import MixedSmall
import OcticTail

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

def tariff (a b : ℕ) (p : Nat.Primes) :=
  OcticScore.rate a p + extra (a.factorization p.val) +
    unitCost * atTwo a * (if p.val=2 then 1 else 0) +
    unitCost * atThree a b * (if p.val=3 then 1 else 0)

theorem extra_price (a : ℕ) : HasPrimeSum (fun p => extra (a.factorization p.val))
    (unitCost * (log (mass a) - 20 * log a)) := by
  refine (((HasPrimeSum.factorization (mass a)).sub
    ((HasPrimeSum.factorization a).const_mul 20)).const_mul unitCost).congr ?_
  intro p
  rw [mass_val]
  rfl

theorem price (a b : ℕ) : HasPrimeSum (tariff a b)
    (0.10006125 * log a - log 2 - log 3 +
    unitCost * (log (mass a) - 20 * log a) +
    unitCost * atTwo a * log 2 + unitCost * atThree a b * log 3) :=
  (((OcticScore.price a).add (extra_price a)).add
    (HasPrimeSum.two.const_mul _)).add (HasPrimeSum.three.const_mul _)

theorem small (a b : ℕ) (p : Nat.Primes) (hp : p.val ≤ 3) :
    tariff a b p ≤ OcticCombined.rate a b p := by
  unfold tariff OcticCombined.rate OcticBinary.rate
  rcases (show p.val = 2 ∨ p.val = 3 by have := p.prop.two_le; omega) with h|h
  · simp only [h,ite_true,show (2:ℕ)≠3 by decide,ite_false,mul_one,mul_zero,add_zero]
    linarith only [localTwo a]
  · simp only [h,ite_true,show (3:ℕ)≠2 by decide,ite_false,mul_one,mul_zero,add_zero]
    linarith only [localThree a b]

theorem four (a b : ℕ) (p : Nat.Primes) (hp : 3 < p.val) (hm : a.factorization p.val ≤ 4) :
    tariff a b p ≤ OcticTail.enhanced a b p := by
  simp only [tariff,OcticTail.enhanced,OcticCombined.rate,OcticBinary.rate,OcticTail.heavyVal,
    ite_eq_right (show p.val ≠ 2 by omega),ite_eq_right (show p.val ≠ 3 by omega),
    mul_zero,add_zero]
  have h := orderFour _ hm
  by_cases h4 : 4 ≤ a.factorization p.val
  · have mem : p.val ∈ a.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    rw [ite_eq_left h4] at h
    rw [ite_eq_left ⟨mem,hp,h4⟩]
    linarith
  · rw [ite_eq_right h4] at h
    simp only [h4,and_false,ite_false,Nat.cast_zero,mul_zero,add_zero]
    linarith

end
end Mixed366
#print axioms Mixed366.extra_price
#print axioms Mixed366.price
#print axioms Mixed366.small
#print axioms Mixed366.four
