import B211Assemble

namespace Erdos366.Prices.LocalCost
open OAI.NumberTheory.Transcendence.Arith
open Erdos366.Prices.Laws Erdos366.Prices.Approx
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The sole nonzero term for a prime scalar occurs at the prime itself. -/
theorem cancel_prime (p : Nat.Primes) {J : Finset Nat.Primes} (hp : p ∈ J) :
    (∑ q ∈ J, Real.log ((primeIndex.symm q).abv (p.val : ℚ))) = -Real.log p.val := by
  have hq (q : Nat.Primes) : (primeIndex.symm q).resPrime = q :=
    primeIndex.apply_symm_apply q
  rw [Finset.sum_eq_single_of_mem p hp]
  · have h := (primeIndex.symm p).abv_resPrime
    rw [hq p] at h
    rw [h, Real.log_inv]
  · intro q _ hne
    rw [unit_of_avoids, Real.log_one]
    rw [hq q, Nat.prime_dvd_prime_iff_eq q.property p.property]
    exact fun h => hne (Subtype.ext h)

/-- The scalar cancellation in Prices 1261–1266 over the rational primes.
Only the divisors of the clearing integer need to be included. -/
theorem cancel_nat {N : ℕ} (hN : 0 < N) (J : Finset Nat.Primes)
    (hJ : ∀ p : Nat.Primes, p.val ∣ N → p ∈ J) :
    (∑ p ∈ J, Real.log ((primeIndex.symm p).abv (N : ℚ))) = -Real.log N := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · simp [hn]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hN)
    have hs : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    have hr := ih m hs hm (fun q hq => hJ q (dvd_mul_of_dvd_right hq p))
    have hl := cancel_prime ⟨p,hp⟩ (hJ ⟨p,hp⟩ (dvd_mul_right _ m))
    have split (q : Nat.Primes) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
        Real.log ((primeIndex.symm q).abv ((x*y : ℕ) : ℚ)) =
          Real.log ((primeIndex.symm q).abv (x : ℚ)) +
          Real.log ((primeIndex.symm q).abv (y : ℚ)) := by
      rw [Nat.cast_mul, map_mul, Real.log_mul]
      · exact ((primeIndex.symm q).abv.pos (Nat.cast_ne_zero.mpr hx.ne')).ne'
      exact ((primeIndex.symm q).abv.pos (Nat.cast_ne_zero.mpr hy.ne')).ne'
    simp only at hl
    simp_rw [fun q => split q p m hp.pos hm]
    rw [Finset.sum_add_distrib, hl, hr, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hm.ne'),
      neg_add]

end
end Erdos366.Prices.LocalCost
