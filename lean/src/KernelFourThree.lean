import KernelFourShape
import KernelFourCert
namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Weighted93 Odd366
variable {u n : ℕ}

theorem cube_interval (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hi : Sieve366.High (n+1)) :
    2^150+1 < u ∧ u < 2^152 ∧ Nat.Coprime u 6 ∧ n.factorization 3 ≤ 2 := by
  have hg : Nat.Full 3 (n+1) := he.symm ▸ Paired366.power_full u 3
  obtain ⟨ht,v,hv,_,hc,_⟩ := Sieve366.high_cube hn hf hg hi
  have ev := Nat.pow_left_injective (by decide : 3≠0) (hv.symm.trans he)
  subst v
  have hu : u^3<2^456 := he ▸ (show n+1<2^456 from lt_of_le_of_lt (le_max_left _ _)
    (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf))
  refine ⟨?_,?_,hc,ht⟩
  · by_contra! h
    have bound := he.trans_le (Nat.pow_le_pow_left h 3)
    rcases hi with a|w
    · exact (by decide : ¬ 5*2^9111 ≤ (((2:ℕ)^150+1)^3)^20*7^35)
        (a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 20)))
    · have dv := CubeTail366.cube_weight_dvd (Nat.succ_pos n) (x:=u) (d:=1) (by simpa)
      rw [one_pow,mul_one] at dv
      have hle := (Nat.le_of_dvd (by positivity) dv).trans (Nat.pow_le_pow_left bound 2)
      exact (by decide : ¬ 5*2^9111 ≤ ((((2:ℕ)^150+1)^3)^2)^10*7^5)
        (w.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 10)))
  · by_contra! h
    exact hu.not_ge ((by decide : (2:ℕ)^456≤(2^152)^3).trans (Nat.pow_le_pow_left h 3))

theorem four_three (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hi : Sieve366.High (n+1)) (hcnt : n.primeFactors.card ≤ 4) : ¬ 3 ∣ n := by
  intro h3
  obtain ⟨lo,up,hc,hv⟩ := cube_interval hn hf he hi
  obtain ⟨hd,hr⟩ := exact_three hn he h3 hv
  have ht : ¬ 2 ∣ u :=
    Nat.prime_two.coprime_iff_not_dvd.mp (hc.symm.coprime_dvd_left (by decide))
  have eq := four_shape hn hf he hcnt (by omega) Nat.prime_three (by decide) hd
  rw [hr,pow_one] at eq
  let e := (u-1).factorization 2
  change u-1=3*2^e at eq
  have hl : 149≤e := by
    by_contra! h
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show e≤148 by omega)
    omega
  have hh : e<151 := by
    by_contra! h
    have z := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  rcases (show e=149 ∨ e=150 by omega) with h|h
  · exact exclude149 hn hf he (by rw [h] at eq;exact eq)
  · exact exclude150 hn hf he (by rw [h] at eq;exact eq)

end Kernel366
#print axioms Kernel366.cube_interval
#print axioms Kernel366.four_three
