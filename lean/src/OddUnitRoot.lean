import OddLift

namespace Odd366

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem small_coord {x y : ℤ} (h : x^2-x*y+y^2=1) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  have h1 : 3*x^2 ≤ 4 := by nlinarith only [h,sq_nonneg (2*y-x)]
  by_contra! bad
  rcases (show x ≤ -2 ∨ 2 ≤ x by omega) with l|l
  · nlinarith only [l,h1,sq_nonneg (x+2)]
  · nlinarith only [l,h1,sq_nonneg (x-2)]

theorem unit_six (e : E) (h : e.norm=1) : e^6=1 := by
  rcases e with ⟨x,y⟩
  have hn : x^2-x*y+y^2=1 := (norm_E (⟨x,y⟩ : E)).symm.trans h
  have hn' : y^2-y*x+x^2=1 := by linarith
  have a := small_coord hn
  have b := small_coord hn'
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    norm_num at hn <;> decide

private theorem prime_mod_six {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p) :
    ∃ k : ℕ, p*p=6*k+1 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  obtain ⟨s,h|h⟩ : ∃ s : ℕ, p=6*s+1 ∨ p=6*s+5 := ⟨p/6,by omega⟩
  · exact ⟨6*s^2+2*s,by rw [h]; ring⟩
  · exact ⟨6*s^2+10*s+4,by rw [h]; ring⟩

/-- Raising a sixth root of unity to the same prime power twice
returns the original root for primes greater than three. -/
theorem absorb_unit {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p)
    (e z : E) (h : e.norm=1) : (e^p*z)^p = e*z^p := by
  obtain ⟨k,hk⟩ := prime_mod_six hp h5
  rw [mul_pow,← pow_mul,hk,pow_succ,pow_mul,unit_six e h,one_pow,one_mul]

end Odd366

#print axioms Odd366.unit_six
#print axioms Odd366.absorb_unit
