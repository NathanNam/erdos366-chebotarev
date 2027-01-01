import OddCube
import OddLarge
import OddFactors

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {n u : ℕ}

theorem root_gt (hn : 0<n) (he : n+1=u^3) : 1<u := by
  by_contra! h
  have := Nat.pow_le_pow_left h 3
  rw [one_pow] at this
  omega

theorem no_prime_power (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (p m : ℕ) (hp : Nat.Prime p) :
    u^2+u+1 ≠ m^p ∧ u^2+u+1 ≠ 3*m^p := by
  have hu := root_gt hn he
  by_cases h : p=2
  · subst p
    exact ⟨no_square hu m,Factor366.no_square_class hn hf he m⟩
  by_cases ht : p=3
  · subst p
    exact no_cubic hn hf he m
  have lo : 5≤p := by
    have h4 : p ≠ 4 := fun z => (by decide : ¬ Nat.Prime 4) (z ▸ hp)
    have := hp.two_le
    omega
  exact not_or.mp (large_prime hu hp lo)

theorem no_power (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (k m : ℕ) (hk : 2≤k) :
    u^2+u+1 ≠ m^k ∧ u^2+u+1 ≠ 3*m^k := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
  obtain ⟨j,hj⟩ := hd
  rw [hj,mul_comm p j,pow_mul]
  exact no_prime_power hn hf he p (m^j) hp

theorem all_cubes (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) : spread n u :=
  spread_of hn hf he (no_power hn hf he)

end Odd366
#print axioms Odd366.no_prime_power
#print axioms Odd366.no_power
#print axioms Odd366.all_cubes
