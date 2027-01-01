import ClassPay

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real

open Weighted93
variable {n : ℕ}

def ceiling (s : Bool) : ℕ := if s then 7444 else 8640

theorem upper (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h3 : Good3 n) (s : Bool) (hs : s=true → Small n) :
    mass (n+1) * 2^(atTwo (n+1)) < 2^ceiling s := by
  by_cases hn' : 2^182 ≤ n
  · by_contra! bad
    have hl := log_le_log (by positivity : (0:ℝ) < 2^ceiling s)
      (by exact_mod_cast bad : (2:ℝ)^ceiling s ≤ (mass (n+1):ℝ) * 2^atTwo (n+1))
    have hh : (0:ℝ) < mass (n+1) := by exact_mod_cast mass_pos _
    rw [log_pow,log_mul hh.ne' (by positivity),log_pow] at hl
    have h := pay hn' h3 hf hg s hs
    have c3 : 1.098612 ≤ log 3 := by beal_num
    unfold unitCost at h
    cases s <;> simp only [ceiling,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at h hl <;>
      linarith only [hl,h,log_two_gt_d9,c3]
  have h := (small_mass (Nat.succ_pos n)).trans
    (Nat.pow_le_pow_left (show n+1 ≤ 2^182 by omega) 38)
  have m : atTwo (n+1) ≤ 230 := by unfold atTwo; split <;> decide
  exact lt_of_le_of_lt (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 2) m))
    (by cases s <;> decide)

theorem mass_upper (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h3 : Good3 n) (s : Bool) (hs : s=true → Small n) :
    mass (n+1) < 2^ceiling s :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity : 0<2^atTwo (n+1)))
    (upper hn hf hg h3 s hs)

theorem good_cut (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h3 : Good3 n) : weight (n+1) < 2^864 := by
  have a := mass_upper hn hf hg h3 false (by simp)
  rw [mass_split hg] at a
  by_contra! b
  exact a.not_ge ((Nat.pow_le_pow_left b 10).trans
    (Nat.le_mul_of_pos_right _ (rest_pos _)))

theorem small_cut (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h3 : Good3 n) (hs : Small n) : weight (n+1) < 2^745 ∧ n+1 < 2^373 := by
  have a := mass_upper hn hf hg h3 true (fun _ => hs)
  rw [mass_split hg] at a
  have k := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (rest_pos _)) a
  have hw : weight (n+1) < 2^745 := by
    by_contra! b
    exact k.not_ge ((by decide : 2^ceiling true ≤ ((2:ℕ)^745)^10).trans (Nat.pow_le_pow_left b _))
  refine ⟨hw,?_⟩
  obtain ⟨x,y,z,hx,hy,hz,_,he,hd⟩ := cube_full_factors (show 0<n+1 by omega) hg
  rw [hd] at hw
  by_contra! high
  rw [he] at high
  have hh := Nat.pow_le_pow_left high 2
  rw [mul_pow,mul_pow,← pow_mul x,← pow_mul y,← pow_mul z] at hh
  have q : x^6*y^8*z^10 ≤ x^6*y^11*z^16 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide)))
      (Nat.pow_le_pow_right hz (by decide))
  exact hw.not_ge ((by decide : (2:ℕ)^745 ≤ (2^373)^2).trans (hh.trans q))

end
end Class366
#print axioms Class366.upper
#print axioms Class366.mass_upper
#print axioms Class366.good_cut
#print axioms Class366.small_cut
