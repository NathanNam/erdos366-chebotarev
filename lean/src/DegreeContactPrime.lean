import DegreeContact

/-! A balanced tree of trial divisions keeps the kernel proof shallow. -/
namespace Global366
set_option maxHeartbeats 4800000
private def trials (n d : ℕ) : ℕ → Bool
  | 0 => n % d != 0
  | k+1 => trials n d k && trials n (d+2^k) k

private theorem trials_ok {n m : ℕ} (k : ℕ) (d : ℕ) (h : trials n d k = true)
    (lo : d ≤ m) (hi : m < d+2^k) : ¬ m ∣ n := by
  induction k generalizing d with
  | zero =>
    have e : m = d := by rw [pow_zero] at hi; omega
    simpa [trials,← e,Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    rw [trials,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    rcases lt_or_ge m (d+2^k) with hs|hs
    · exact ih _ h.1 lo hs
    · exact ih _ h.2 hs (by omega)

private theorem last_trials : trials 2989634281 2 16 = true := by decide +kernel

theorem last_exception_prime : Nat.Prime 2989634281 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide,fun m hm hi => trials_ok 16 2 last_trials hm ?_⟩
  exact lt_of_le_of_lt hi (Nat.sqrt_lt.mpr (by decide))
end Global366
#print axioms Global366.last_exception_prime
