import FactorEnd

namespace Sieve366
open Weighted93
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 12000

/-- Removing order five at 5 discharges the second of the two upper-range shapes. -/
theorem top {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) (h5 : (n+1).factorization 5 ≠ 5) :
    ∃ u : ℕ, n+1=u^3 ∧ Squarefree u ∧ Nat.Coprime u 6 ∧ Factor366.primitiveHit n u := by
  obtain ⟨u,hs,hc,h⟩ := CubeTail366.two_shapes hn hf hg hi
  rcases h with ⟨he,_⟩ | ⟨he,_⟩
  · exact ⟨u,he,hs,hc,Factor366.all_cubes hn hf he⟩
  · have hp : Nat.Prime 5 := by decide
    have lt := Mixed366.high_orders (Mixed366.high_data hf hg hi).1 hp
    have dv : 5^5 ∣ n+1 := by rw [he]; exact dvd_mul_right _ _
    have le : 5 ≤ (n+1).factorization 5 :=
      (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp dv
    omega

theorem top_size {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) (h5 : (n+1).factorization 5 ≠ 5) :
    2^455 ≤ n+1 ∧ n+1 < 2^456 ∧ n.factorization 3 ≤ 2 ∧
      ∀ p ∈ (n+1).primeFactors, 3 < p ∧ (n+1).factorization p=3 := by
  obtain ⟨u,he,_⟩ := top hn hf hg hi h5
  have dv := CubeTail366.cube_weight_dvd (Nat.succ_pos n) (x:=u) (d:=1) (by simpa)
  rw [one_pow,mul_one] at dv
  have le := hi.trans (Nat.le_of_dvd (by positivity) dv)
  change 2^910 ≤ (n+1)^2 at le
  have lo : 2^455 ≤ n+1 := by
    by_contra! bad
    have lt := Nat.pow_lt_pow_left bad (by decide : 2≠(0:ℕ))
    exact lt.not_ge ((by decide : ((2:ℕ)^455)^2 ≤ 2^910).trans le)
  have ub : n+1 < 2^456 := lt_of_le_of_lt (le_max_left _ _)
    (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf)
  exact ⟨lo,ub,OcticTail.primes hn hf hg (by omega)⟩

#print axioms top
#print axioms top_size
end Sieve366
