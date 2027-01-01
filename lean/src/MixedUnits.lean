import PairedDivisor
import PairedLast
import PairedHigher
import Price93

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

/-- Units of one twentieth of the residual coefficient of log a. -/
def unitCost : ℝ := (0.10006125 - 1/12)/20

def units (m : ℕ) : ℕ :=
  if m ≤ 3 then 20*m else if m = 4 then 115 else if m = 5 then 164
  else if m = 6 then 35*m else if m = 7 then 36*m else if m ≤ 9 then 37*m else 38*m

def extra (m : ℕ) : ℝ := unitCost * ((units m : ℝ) - 20 * (m : ℝ))

def atTwo (a : ℕ) : ℕ := if 3 ≤ a.factorization 2 then 230 else 0
def atThree (a b : ℕ) : ℕ :=
  if 3 ≤ a.factorization 3 then 90 else if 3 ≤ b.factorization 3 then 290 else 0

theorem unit_pos : 0 < unitCost := by unfold unitCost; norm_num

theorem units_bound (m : ℕ) : units m ≤ 38*m := by
  unfold units
  split_ifs <;> omega

theorem orderFour (m : ℕ) (hm : m ≤ 4) :
    extra m ≤ if 4 ≤ m then (0.0074:ℝ) * m else 0 := by
  unfold extra units unitCost
  interval_cases m <;> norm_num

theorem orderHigh (m : ℕ) (hm : 5 ≤ m) :
    ∃ k r d, Tier k r d ∧ k ≤ m ∧ extra m ≤ d * m := by
  by_cases h : m ≤ 9
  · interval_cases m
    · exact ⟨5,_,_,tier5,by decide,by norm_num [extra,units,unitCost]⟩
    · exact ⟨6,_,_,tier6,by decide,by norm_num [extra,units,unitCost]⟩
    · exact ⟨7,_,_,tier7,by decide,by norm_num [extra,units,unitCost]⟩
    · exact ⟨8,_,_,tier8,by decide,by norm_num [extra,units,unitCost]⟩
    · exact ⟨8,_,_,tier8,by decide,by norm_num [extra,units,unitCost]⟩
  refine ⟨10,_,_,tier10,by omega,?_⟩
  have h' : units m = 38*m := by unfold units; split_ifs <;> omega
  unfold extra unitCost
  rw [h',Nat.cast_mul,Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α:=ℝ) m]

end
end Mixed366
#print axioms Mixed366.unit_pos
#print axioms Mixed366.units_bound
#print axioms Mixed366.orderFour
#print axioms Mixed366.orderHigh
