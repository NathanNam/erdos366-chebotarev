import FullEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

open Real
def prize (b : Bool) : ℝ := if b then 1.6503609 else 0.7510763
def pay (a : ℕ) (p : Nat.Primes) : ℝ :=
  0.10005988*a.factorization p.val - (if p.val=2 then 1 else 0) -
    (if p.val=3 then 1 else 0)

theorem price (a : ℕ) : HasPrimeSum (pay a) (0.10005988*log a-log 2-log 3) :=
  ((((HasPrimeSum.factorization a).const_mul _).sub HasPrimeSum.two).sub HasPrimeSum.three)

theorem floor_score (b : Bool) : prize b ≤ score 3.8652 (hex.weightLog b) 3 2 := by
  cases b <;> simp [prize,score,weightLog] <;> beal_num

theorem budget_ceiling :
    log 8/6 + 0.0001 + log 3/2 + max 0 (log 24 + budget 3.8652) + log 2 + log 3 <
    (0.10005988 - 1/12) * (455.61*log 2) := by
  unfold budget
  beal_num

end
end Full366
#print axioms Full366.price
#print axioms Full366.floor_score
#print axioms Full366.budget_ceiling
