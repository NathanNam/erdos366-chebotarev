import MixedGains
import MixedResidual

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Weighted93
def tax (a b : ℕ) := 2^atTwo a * 3^atThree a b

theorem tax_pos (a b : ℕ) : 0 < tax a b := by unfold tax; positivity

theorem tax_bound (a b : ℕ) : tax a b ≤ 2^810 := by
  have u : atTwo a ≤ 230 := by unfold atTwo; split <;> omega
  have v : atThree a b ≤ 290 := by unfold atThree; split_ifs <;> omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) u)
    (Nat.pow_le_pow_right (by decide : 0<3) v)).trans (by decide)

variable {n : ℕ}

theorem ceiling (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    mass (n+1) * tax (n+1) n < 5*2^9111 := by
  by_cases hn : 2^182 ≤ n
  · by_contra! bad
    have hl := log_le_log (by positivity : (0:ℝ) < 5*2^9111)
      (by exact_mod_cast bad : (5:ℝ)*2^9111 ≤ (mass (n+1):ℝ) * tax (n+1) n)
    have hh : (0:ℝ) < mass (n+1) := by exact_mod_cast mass_pos _
    unfold tax at hl
    push_cast at hl
    rw [log_mul (by norm_num) (by positivity), log_pow, log_mul hh.ne' (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat] at hl
    have h := weighted hn hf hg
    have l5 : (1.609:ℝ) ≤ log 5 := by beal_num
    unfold unitCost at h
    linarith only [h,hl,log_two_gt_d9,l5]
  have h := (small_mass (Nat.succ_pos n)).trans
    (Nat.pow_le_pow_left (show n+1 ≤ 2^182 by omega) 38)
  exact lt_of_le_of_lt (Nat.mul_le_mul h (tax_bound _ _)) (by decide)

theorem budget_bound (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    weight (n+1)^10 * (rest (n+1) * tax (n+1) n) < 5*2^9111 := by
  rw [← mul_assoc,← mass_split hg]
  exact ceiling hf hg

theorem weight_bound (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    weight (n+1) < 2^912 := by
  by_contra! hi
  have h := Nat.pow_le_pow_left hi 10
  have hl := Nat.le_mul_of_pos_right (weight (n+1)^10) (Nat.mul_pos (rest_pos (n+1)) (tax_pos (n+1) n))
  exact (budget_bound hf hg).not_ge ((show 5*2^9111 ≤ ((2:ℕ)^912)^10 by decide).trans (h.trans hl))

theorem high_cut (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) {k r : ℕ}
    (hi : 2^k ≤ weight (n+1)) (hr : 5*2^9111 ≤ ((2:ℕ)^k)^10 * r) :
    rest (n+1) * tax (n+1) n < r := by
  by_contra! bad
  exact (budget_bound hf hg).not_ge (hr.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hi _) bad))

end
end Mixed366
#print axioms Mixed366.tax_pos
#print axioms Mixed366.tax_bound
#print axioms Mixed366.ceiling
#print axioms Mixed366.budget_bound
#print axioms Mixed366.weight_bound
#print axioms Mixed366.high_cut
