import OcticBinary
import OcticRoots
import Consecutive

/- No search is used. Of the earlier end results only the public comparison
   is invoked. -/
namespace OcticBinary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OcticGlobal Real
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxHeartbeats 900000

theorem charge {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (big : 2^182 ≤ n) :
    (0.10006125-1/12)*log ((n:ℝ)+1) + saved ((n+1).factorization 2)*log 2 < 5.284 := by
  let B : ℤ := -(n:ℤ)
  have hb : B.natAbs = n := by unfold B; omega
  have ha : (B-1).natAbs = n+1 := by unfold B; omega
  obtain ⟨X,hx⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (show 0 < 2 by decide)
  obtain ⟨w,h⟩ := factored_exists X
  obtain ⟨v,h'⟩ := factored_exists (-X)
  have localCosts := scores h h' hx (by omega) (by omega) (hb.symm ▸ hf) (ha.symm ▸ hg)
  have res := OcticGlobal.bound Consecutive366.comparison h h' hx (by omega)
    (by norm_num : (1:ℝ)<3.87) (price _) localCosts
  rw [hb,ha,Nat.cast_add,Nat.cast_one] at res
  have near : log n ≤ log ((n:ℝ)+1) := log_le_log (by positivity) (by linarith)
  linarith only [near,res,OcticScore.numeric]

private theorem cutoff {n k : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hk : 183 ≤ k)
    (enough : 5.284 ≤ ((0.10006125-1/12)*k + saved ((n+1).factorization 2))*log 2) :
    n+1 < 2^k := by
  by_contra! high
  have prev := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hk
  have low : 2^182 ≤ n := by omega
  have hh : (k:ℝ)*log 2 ≤ log ((n:ℝ)+1) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast high)
  linarith only [charge hn hf hg low,hh,enough]

theorem odd {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (ho : Odd n) : n+1 < 2^444 := by
  have hd : 2 ∣ n+1 := by obtain ⟨k,hk⟩ := ho;omega
  have hi := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp
    (hg _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,Nat.succ_ne_zero n⟩))
  have lb : 0.1998 ≤ saved ((n+1).factorization 2) := by
    have ge : (3:ℝ) ≤ (n+1).factorization 2 := by exact_mod_cast hi
    unfold saved
    split_ifs <;> first | omega | linarith
  apply cutoff hn hf hg (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right lb (show 0 ≤ log 2 by linarith [log_two_gt_d9]),
    log_two_gt_d9]

theorem sixteen {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hd : 16 ∣ n+1) : n+1 < 2^407 := by
  have hi : 4 ≤ (n+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hd
  have lb : 0.8203 ≤ saved ((n+1).factorization 2) := by
    have ge : (4:ℝ) ≤ (n+1).factorization 2 := by exact_mod_cast hi
    unfold saved
    split_ifs <;> first | omega | linarith
  apply cutoff hn hf hg (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right lb (show 0 ≤ log 2 by linarith [log_two_gt_d9]),
    log_two_gt_d9]

theorem exact_four {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (he : (n+1).factorization 2 = 4) : n+1 < 2^401 := by
  apply cutoff hn hf hg (by decide)
  norm_num only [Nat.cast_ofNat]
  simp [he,saved]
  linarith only [log_two_gt_d9]

theorem sixty_four {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hd : 64 ∣ n+1) : n+1 < 2^394 := by
  have hi : 6 ≤ (n+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hd
  have lb : 1.036 ≤ saved ((n+1).factorization 2) := by
    have ge : (6:ℝ) ≤ (n+1).factorization 2 := by exact_mod_cast hi
    unfold saved
    split_ifs <;> first | omega | linarith
  apply cutoff hn hf hg (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right lb (show 0 ≤ log 2 by linarith [log_two_gt_d9]),
    log_two_gt_d9]

end
end OcticBinary
#print axioms OcticBinary.charge
#print axioms OcticBinary.odd
#print axioms OcticBinary.sixteen
#print axioms OcticBinary.exact_four
#print axioms OcticBinary.sixty_four
