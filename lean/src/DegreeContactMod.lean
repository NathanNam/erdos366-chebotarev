import DegreeContactPrime
import DegreeContactSeven

/-! For a prime on either side of the pair, a form-seven contact
forces one of seven explicit residue characteristics. -/
namespace Global366
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def sevenExceptions : Finset ℕ := {2,3,5,11,67,643,2989634281}

variable {R : Type} [CommRing R] [IsDomain R]
variable {p : Nat.Primes} {t : R}

theorem seven_residue (hp : ∀ n : ℕ, (n:R) = 0 ↔ p.val ∣ n) (hq : sevenForm t = 0)
    (he : (t^2-1)*(t^2-9)^3 = 0 ∨ t^4+18*t^2-27=0) :
    p.val ∈ sevenExceptions := by
  by_contra hn
  have non (n : ℕ) (h : Nat.Prime n) (hm : n ∈ sevenExceptions) : (n:R) ≠ 0 := by
    intro hz
    exact hn ((Nat.prime_dvd_prime_iff_eq p.prop h).mp ((hp n).mp hz) ▸ hm)
  have h2 : (2:R) ≠ 0 := by simpa using non 2 (by decide) (by decide)
  have h3 : (3:R) ≠ 0 := by simpa using non 3 (by decide) (by decide)
  have h5 : (5:R) ≠ 0 := by simpa using non 5 (by decide) (by decide)
  have h11 : (11:R) ≠ 0 := by simpa using non 11 (by decide) (by decide)
  have h67 : (67:R) ≠ 0 := by simpa using non 67 (by decide) (by decide)
  have h643 : (643:R) ≠ 0 := by simpa using non 643 (by decide +kernel) (by decide +kernel)
  have hbig : (2989634281:R) ≠ 0 := by
    simpa using non 2989634281 last_exception_prime (by decide)
  unfold sevenForm at hq
  rcases he with ha|hb
  · have hprod : (t-1)*(t+1)*((t-3)*(t+3))^3 = 0 := by linear_combination ha
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at hprod
    rcases hprod with (h|h)|(h|h)
    · apply mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 5 h3)
      linear_combination hq+(-343*t-629)*h
    · apply mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 h5)
      linear_combination hq+(57-343*t)*h
    · apply mul_ne_zero (pow_ne_zero 6 h2) h67
      linear_combination hq+(-343*t-1315)*h
    · apply mul_ne_zero (pow_ne_zero 2 h2) h643
      linear_combination hq+(743-343*t)*h
  · apply mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h11)) hbig
    linear_combination (-561755480*t^3 + 1803614736*t^2 - 11053731832*t + 31447019296)*hq
      + (192682129640*t - 457977787168)*hb

theorem seven_reduce (hp : ∀ n : ℕ, (n:R) = 0 ↔ p.val ∣ n) {a b : ℕ}
    (hadj : b + 1 = a) (h : p.val ∈ Profile366.primes a b)
    (hq : sevenForm t = 0)
    (he : (t^2-1)*(t^2-9)^3 + 64*(a:R)*t^6 = 0) :
    p.val ∈ sevenExceptions := by
  simp only [Profile366.primes, mem_insert, mem_union] at h
  rcases h with h|h|h|h
  · rw [h]; decide
  · rw [h]; decide
  · apply seven_residue hp hq
    left
    have h0 := (hp a).mpr (Nat.mem_primeFactors.mp h).2.1
    simpa [h0] using he
  · apply seven_residue hp hq
    right
    have h0 := (hp b).mpr (Nat.mem_primeFactors.mp h).2.1
    rw [← hadj,Nat.cast_add,h0,zero_add,Nat.cast_one] at he
    apply (sq_eq_zero_iff).mp
    linear_combination he
end
end Global366
#print axioms Global366.seven_residue
#print axioms Global366.seven_reduce
