import ProgBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M q b : ℕ}

theorem unit_multiplier (hm : M.Prime) (hq : ¬ M ∣ q) : IsUnit (q : ZMod M) := by
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hm.coprime_iff_not_dvd]
  exact hq

theorem label_ok (hb : b ∈ Ico 1 M) : ¬ M ∣ b :=
  Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2

theorem back_forward (hm : M.Prime) (hq : ¬ M ∣ q) (hb : b ∈ Ico 1 M) :
    back M q (q*b%M) = b := by
  rw [back,ZMod.natCast_mod,Nat.cast_mul,← mul_assoc,
    ZMod.inv_mul_of_unit _ (unit_multiplier hm hq), one_mul,ZMod.val_natCast,
    Nat.mod_eq_of_lt (mem_Ico.mp hb).2]

theorem forward_back (hm : M.Prime) (hq : ¬ M ∣ q) (hb : b ∈ Ico 1 M) :
    q*back M q b % M = b := by
  let : NeZero M := ⟨hm.ne_zero⟩
  rw [← ZMod.val_natCast,Nat.cast_mul,back,ZMod.natCast_zmod_val,← mul_assoc,
    ZMod.mul_inv_of_unit _ (unit_multiplier hm hq),one_mul,ZMod.val_natCast,
    Nat.mod_eq_of_lt (mem_Ico.mp hb).2]

theorem back_mem (hm : M.Prime) (hq : ¬ M ∣ q) (hb : b ∈ Ico 1 M) :
    back M q b ∈ Ico 1 M := by
  let : NeZero M := ⟨hm.ne_zero⟩
  refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,ZMod.val_lt _⟩
  intro h
  have he := forward_back hm hq hb
  rw [h,mul_zero,Nat.zero_mod] at he
  exact (Nat.ne_of_gt (mem_Ico.mp hb).1) he.symm

theorem power_dvd (hm : M.Prime) (p : Nat.Primes) (r : ℕ) :
    M ∣ p.val^(r+1) ↔ p.val = M := by
  constructor
  · intro h
    exact ((Nat.dvd_prime_two_le p.prop hm.two_le).mp (hm.dvd_of_dvd_pow h)).symm
  · intro h
    rw [h]
    exact dvd_pow_self M (Nat.succ_ne_zero r)

theorem along_column (hm : M.Prime) (p : Nat.Primes) (r : ℕ) (x y : ℕ → ℝ) :
    along M p (r+1) x y = avg M (fun b => y b * column M (p.val^(r+1)) b x) := by
  by_cases he : p.val = M
  · simp only [along,column,power_dvd hm p r,ite_eq_left he,avg]
    rw [← sum_mul]
    ring
  · rw [along,ite_eq_right he,← avg_perm_power hm p he (r+1)
      (fun b => y b * column M (p.val^(r+1)) b x)]
    unfold avg
    congr 1
    apply sum_congr rfl
    intro b hb
    have h := mt (power_dvd hm p r).mp he
    simp only [column,ite_eq_right h,back_forward hm h hb]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms unit_multiplier
#print axioms label_ok
#print axioms back_forward
#print axioms forward_back
#print axioms back_mem
#print axioms power_dvd
#print axioms along_column
