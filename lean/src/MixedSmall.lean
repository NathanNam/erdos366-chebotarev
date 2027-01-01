import MixedUnits

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

theorem extra_le (m : ℕ) : extra m ≤ 0.0151 * (m:ℝ) := by
  have e : (units m:ℝ) ≤ 38 * (m:ℝ) := by exact_mod_cast units_bound m
  unfold extra unitCost
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem localTwo (a : ℕ) :
    extra (a.factorization 2) + unitCost * atTwo a ≤ OcticBinary.saved (a.factorization 2) := by
  unfold atTwo
  generalize a.factorization 2 = m
  by_cases h : m ≤ 5
  · interval_cases m <;> norm_num [OcticBinary.saved,extra,unitCost,units]
  have h' := extra_le m
  have hm : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  simp only [OcticBinary.saved,ite_eq_right (show m ≠ 0 by omega),
    ite_eq_right (show m ≠ 3 by omega),ite_eq_right (show m ≠ 4 by omega),
    ite_eq_right (show m ≠ 5 by omega),ite_eq_left (show 3 ≤ m by omega),Nat.cast_ofNat]
  unfold unitCost
  linarith

theorem localThree (a b : ℕ) :
    extra (a.factorization 3) + unitCost * atThree a b ≤ OcticScore.refund3 a b := by
  unfold atThree OcticScore.refund3
  dsimp only
  generalize a.factorization 3 = m
  by_cases h : m ≤ 4
  · interval_cases m <;> norm_num [OcticScore.branchBonus,extra,unitCost,units] <;>
      split_ifs <;> norm_num [unitCost]
  have h' := extra_le m
  have hm : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  simp only [OcticScore.branchBonus,ite_eq_right (show m ≠ 3 by omega),
    ite_eq_right (show m ≠ 4 by omega),ite_eq_left (show 3 ≤ m by omega),
    Bool.false_eq_true,ite_true,ite_false,Nat.cast_ofNat]
  unfold unitCost
  linarith

end
end Mixed366
#print axioms Mixed366.extra_le
#print axioms Mixed366.localTwo
#print axioms Mixed366.localThree
