import OddUnit
import OddArg
import OddQuadratic

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

theorem no_square {u : ℕ} (hu : 1<u) (m : ℕ) : u^2+u+1 ≠ m^2 := by
  intro h
  rcases le_or_gt m u with t|t
  · linarith only [h,Nat.pow_le_pow_left t 2]
  · linarith only [h,hu,Nat.pow_le_pow_left t 2]

/-- No common exponent at least five and prime, for the two
    orientations. No height or fullness assumption. -/
theorem large_prime {u m p : ℕ} (hu : 1<u) (hp : Nat.Prime p) (h5 : 5≤p)
    (he : u^2+u+1=m^p ∨ u^2+u+1=3*m^p) :
    False := by
  have hm : 1<m := by
    by_contra! h
    have ht := Nat.pow_le_pow_left h p
    rw [one_pow] at ht
    have hu2 : 4 ≤ u^2 := (by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left hu 2)
    omega
  have hd : ¬(2:ℤ) ∣ (m:ℤ) := by
    intro h
    have hd : 2 ∣ m^p := dvd_pow (show 2 ∣ m by exact_mod_cast h) hp.ne_zero
    have ht : 2 ∣ u^2+u+1 := by omega
    rw [← Nat.modEq_zero_iff_dvd] at ht
    unfold Nat.ModEq at ht
    rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod] at ht
    have h2 := Nat.mod_lt u (by decide : 0<2)
    interval_cases u%2 <;> norm_num at ht
  obtain ⟨k,t,hk,ht,z,hz⟩ := power_exists (by exact_mod_cast hu : 1<(u:ℤ))
    (by exact_mod_cast hm : 1<(m:ℤ)) hd hp h5 (by exact_mod_cast he)
  exact absurd_power (@even_linear) (@even_quadratic) hp h5 hk ht z hz

end Odd366
#print axioms Odd366.no_square
#print axioms Odd366.large_prime
