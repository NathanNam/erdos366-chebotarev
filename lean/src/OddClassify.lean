import OddCube
import OddLarge

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {k m u : ℕ}

/-- The factor divided by three cannot be an odd power of exponent >1.
This statement is uniform in u. -/
theorem shared_odd (hu : 1<u) (hk : 1<k) (ho : Odd k)
    (h : u^2+u+1=3*m^k) : False := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
  have h2 : p ≠ 2 := by
    intro he
    rw [he] at hd
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
  obtain ⟨d,e⟩ := hd
  rw [e,mul_comm p d,pow_mul] at h
  by_cases h3 : p=3
  · subst p
    exact shared hu h
  have h4 : p ≠ 4 := fun z => (by decide : ¬ Nat.Prime 4) (z ▸ hp)
  have := hp.two_le
  exact large_prime (p:=p) (m:=m^d) hu hp (by omega) (Or.inr h)

/-- Classify all powers in the separate case throughout the required range,
    without assuming anything about u³-1. -/
theorem separate (hu : 1<u) (hb : u<2^152) (hk : 1<k) (h : u^2+u+1=m^k) :
    u=18 ∧ m=7 ∧ k=3 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
  obtain ⟨d,e⟩ := hd
  rw [e,mul_comm p d,pow_mul] at h
  by_cases h2 : p=2
  · subst p
    exact (no_square hu _ h).elim
  by_cases h3 : p=3
  · subst p
    obtain ⟨ha,h7⟩ := cube_only hu hb h
    have hd : d=1 := by
      by_contra he
      have hd' : 2≤d := by omega
      have div : 7 ∣ m := (by decide : Nat.Prime 7).dvd_of_dvd_pow (n:=d)
        (by rw [h7])
      have t : 7^2 ∣ 7 := by
        exact h7 ▸ ((pow_dvd_pow_of_dvd div 2).trans (pow_dvd_pow m hd'))
      exact (by decide : ¬(7:ℕ)^2 ∣ 7) t
    rw [hd,pow_one] at h7
    exact ⟨ha,h7,by omega⟩
  have h4 : p ≠ 4 := fun z => (by decide : ¬ Nat.Prime 4) (z ▸ hp)
  have := hp.two_le
  exact (large_prime (m:=m^d) hu hp (by omega) (Or.inl h)).elim

end Odd366
#print axioms Odd366.shared_odd
#print axioms Odd366.separate
