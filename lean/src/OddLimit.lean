import OddCount

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Weighted93
variable {n : ℕ}

def twoPrimes (n : ℕ) : Prop :=
  ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p%3=1 ∧ q%3=1 ∧ p≠q ∧
    p^3 ∣ n ∧ q^2 ∣ n ∧ Odd (n.factorization p) ∧ ¬n.factorization p ∣ n.factorization q

theorem two {u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) : twoPrimes n := by
  obtain ⟨p,q,hp,hq,hne,ho,h3,hh⟩ := (all_cubes hn hf he).1
  have en := pred_factor (root_gt hn he) he
  exact ⟨p,q,hp.1,hq.1,hp.2.2.1,hq.2.2.1,hne,
    by rw [en]; exact dvd_mul_of_dvd_right h3 _,
    by rw [en]; exact dvd_mul_of_dvd_right hq.2.2.2.2.2 _,ho,hh⟩

theorem high (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : Sieve366.High (n+1)) : twoPrimes n ∧ 4 ≤ n.primeFactors.card := by
  obtain ⟨_,u,he,_,hc,_⟩ := Sieve366.high_cube hn hf hg hi
  have hu : u^3<2^456 := he ▸ (show n+1<2^456 from lt_of_le_of_lt (le_max_left _ _)
    (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf))
  refine ⟨two hn hf he, four hn hf he ?_ hu hc⟩
  by_contra! h
  have bound := he.trans_le h
  rcases hi with a|w
  · exact (by decide : ¬ 5*2^9111 ≤ (((2:ℕ)^150+1)^3)^20*7^35)
      (a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 20)))
  · have dv := CubeTail366.cube_weight_dvd (Nat.succ_pos n) (x:=u) (d:=1) (by simpa)
    rw [one_pow,mul_one] at dv
    have hle := (Nat.le_of_dvd (by positivity) dv).trans (Nat.pow_le_pow_left bound 2)
    exact (by decide : ¬ 5*2^9111 ≤ ((((2:ℕ)^150+1)^3)^2)^10*7^5)
      (w.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 10)))

theorem sparse (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hs : ¬twoPrimes n ∨ n.primeFactors.card ≤ 3) :
    (n+1)^20*7^35 < 5*2^9111 ∧ weight (n+1)^10*7^5 < 5*2^9111 ∧
    n+1 < 2^451 ∧ weight (n+1) < 2^910 := by
  have no : ¬ Sieve366.High (n+1) := by
    intro hi
    obtain ⟨ht,hc⟩ := high hn hf hg hi
    rcases hs with h|h
    · exact h ht
    · omega
  exact ⟨lt_of_not_ge (fun ha => no (.inl ha)),lt_of_not_ge (fun hw => no (.inr hw)),
    lt_of_not_ge (fun ha => no (Sieve366.large (.inl ha))),
    lt_of_not_ge (fun hw => no (Sieve366.large (.inr hw)))⟩

end Odd366
#print axioms Odd366.two
#print axioms Odd366.high
#print axioms Odd366.sparse
