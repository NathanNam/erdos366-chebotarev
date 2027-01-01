import FullAttain

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

open Real Weighted93

theorem log_upper (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    log (↑(n+1:ℕ)) < 455.61*log 2 := by
  by_cases hi : 2^451 ≤ n+1
  · let B := -(n:ℤ)
    have eb : B.natAbs = n := by simp [B]
    have big : 2^182 ≤ B.natAbs := eb.symm ▸ (show 2^182 ≤ n by omega)
    have a := OcticGlobal.assembled Consecutive366.comparison big
      (by norm_num : (1:ℝ)<3.8652) (price (n+1))
      (fun _ _ _ hx h h' => earn hn hf hg hi h h' hx)
    rw [eb] at a
    have u := log_le_log (by exact_mod_cast hn : (0:ℝ)< n)
      (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
    linarith only [a,u,budget_ceiling]
  · have z := log_lt_log (by positivity : (0:ℝ)<↑(n+1:ℕ))
      (show (↑(n+1:ℕ):ℝ)<2^451 by exact_mod_cast (lt_of_not_ge hi))
    rw [log_pow,Nat.cast_ofNat] at z
    linarith only [z,log_two_gt_d9]

set_option exponentiation.threshold 50000 in
theorem size (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (n+1)^100 < 2^45561 := by
  have lo := log_upper hn hf hg
  have h : (↑(n+1:ℕ):ℝ)^100 < 2^45561 := by
    apply lt_of_not_ge
    intro h
    have z := log_le_log (by positivity : (0:ℝ)<2^45561) h
    rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at z
    linarith only [lo,z]
  exact_mod_cast h

set_option exponentiation.threshold 50000 in
theorem weight_size (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    weight (n+1)^50 < 2^45561 := by
  by_cases hi : 2^910 ≤ weight (n+1)
  · obtain ⟨_,r,he,_⟩ := Sieve366.high_cube hn hf hg (Sieve366.large (.inr hi))
    have dv := CubeTail366.cube_weight_dvd (Nat.succ_pos n) (x:=r) (d:=1) (by simpa)
    rw [one_pow,mul_one] at dv
    have h := Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) dv) 50
    rw [← pow_mul] at h
    exact h.trans_lt (size hn hf hg)
  · have h := Nat.pow_le_pow_left (le_of_not_ge hi) 50
    rw [← pow_mul] at h
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))

end
end Full366
#print axioms Full366.log_upper
#print axioms Full366.size
#print axioms Full366.weight_size
