import PairedMixed
import PairedBounds
import PairedLast

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

theorem mixed_bound {n : ℕ} (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) {g : Nat.Primes → ℝ} {z : ℝ}
    (hpay : Payable (n+1) g) (hs : HasPrimeSum g z) :
    (0.10006125-1/12)*log (↑(n+1:ℕ)) + z < 5.28323 := by
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have ea : (B-1).natAbs = n+1 := by unfold B; omega
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have h0 : Payable (B-1).natAbs g := by rwa [ea]
  have a := OcticGlobal.assembled Consecutive366.comparison big
    (by norm_num : (1:ℝ)<3.87) ((OcticScore.price (B-1).natAbs).add hs)
    (fun _ _ _ hx h h' => mixed_scores h0 h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg))
  rw [ea,eb] at a
  have u := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  linarith only [a,u,OcticScore.sharper_cost]

variable {k n z : ℕ} {d : ℝ} {r : Bool → ℝ}

theorem Tier.payable (ht : Tier k r d) (hd : 0 ≤ d) (hz : Nat.Full k z) (hdiv : z ∣ n+1) :
    Payable (n+1) (fun p => d * z.factorization p.val) := by
  intro p
  by_cases hp : p.val ∣ z
  · have zne : z ≠ 0 := (Nat.pos_of_dvd_of_pos hdiv (Nat.succ_pos _)).ne'
    have he := (Nat.factorization_le_iff_dvd zne (Nat.succ_ne_zero _)).mpr hdiv p.val
    exact Or.inr ⟨k,r,d,ht,(val_ge hz hp zne).trans he,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hd⟩
  left
  change d * (z.factorization p.val : ℝ) ≤ 0
  rw [Nat.factorization_eq_zero_of_not_dvd hp,Nat.cast_zero,mul_zero]

theorem Tier.divisor (ht : Tier k r d) (hd : 0 ≤ d) (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) (hz : Nat.Full k z) (hdiv : z ∣ n+1) :
    (0.10006125-1/12)*log (↑(n+1:ℕ)) + d * log z < 5.28323 :=
  mixed_bound hn hf hg (ht.payable hd hz hdiv) ((HasPrimeSum.factorization z).const_mul d)

theorem divisor_bound (ht : Tier k r d) (hd : 0 ≤ d) {bits : ℕ} (hb : 183 ≤ bits)
    (he : 5.28323 ≤ (0.10006125+d-1/12)*bits*0.69314718)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hz : Nat.Full k z) (hdiv : z ∣ n+1) : z < 2^bits := by
  by_contra! high
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hn : 2^182 ≤ n := by
    have := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans high
    omega
  have lo := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^bits)
    (by exact_mod_cast high : (2:ℝ)^bits ≤ z)
  rw [log_pow] at lo
  have hl := mul_le_mul_of_nonneg_left (show (0.69314718:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) bits)
  have ha := mul_le_mul_of_nonneg_left (hl.trans lo)
    (show 0 ≤ 0.10006125+d-1/12 by linarith)
  have hi := log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hdiv (Nat.succ_pos n) : (0:ℝ)<z)
    (by exact_mod_cast hle : (z:ℝ) ≤ ↑(n+1:ℕ))
  linarith only [ha,hi,ht.divisor hd hn hf hg hz hdiv,he]

theorem six_divisor (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hz : Nat.Full 6 z) (hdiv : z ∣ n+1) : z < 2^261 :=
  divisor_bound tier6 (by norm_num) (by decide) (by norm_num) hf hg hz hdiv

theorem high_divisor (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hz : Nat.Full 13 z) (hdiv : z ∣ n+1) : z < 2^235 :=
  divisor_bound tier13 (by norm_num) (by decide) (by norm_num) hf hg hz hdiv

end
end Paired366
open Paired366
#print axioms Paired366.mixed_bound
#print axioms Paired366.Tier.payable
#print axioms Paired366.Tier.divisor
#print axioms Paired366.divisor_bound
#print axioms Paired366.six_divisor
#print axioms Paired366.high_divisor
